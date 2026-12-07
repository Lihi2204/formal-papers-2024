# Structural Stability Hypothesis of Dual Unitary Quantum Chaos (`arXiv:2402.19096v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *"Structural Stability Hypothesis of Dual Unitary Quantum Chaos"* by Jonathon Riddell, Curt von Keyserlingk, Tomaž Prosen, and Bruno Bertini (`arXiv:2402.19096v2`; published as Phys. Rev. Research 6, 033226, 2024).

All definitions, lemmas, propositions, theorems, and counterexamples live in `namespace Papers.arxiv_2402_19096` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Module Map

- [Papers/arxiv-2402.19096.lean](Papers/arxiv_2402_19096/) — Top-level umbrella re-exporting all 20 modules below.
- [Defs.lean](Papers/arxiv_2402_19096/Defs.lean) — Brickwork Floquet gates (`twoQubitGate`, `minimalGate`), even/odd brickwork layers, cyclic shift `siteShift`, dual-unitarity (`IsDualUnitary`), SFF definition (`spectralFormFactor`), Pauli matrices, and Bell/operator-vector correspondences (`opToState`, `conjMat`).
- [TwoQubitFidelity.lean](Papers/arxiv_2402_19096/TwoQubitFidelity.lean) — Unitarity of brickwork Floquet circuits (`floquetOperator_mem_unitaryGroup`), dual-unitarity at `J₁ = J₂ = π/4`, and exact closed-form Uhlmann fidelity (`uhlmannFidelity_minimalGate`) and extremality for the minimal model.
- [FloquetTransfer.lean](Papers/arxiv_2402_19096/FloquetTransfer.lean) — Reduction of the averaged spectral form factor `K(t, L)` to `Re tr(T^L)` for the transfer matrix `sffTransferMatrix` via cyclic trace shifts and Fubini/Haar-like disorder factorization (`spectralFormFactor_eq_sffTransferMatrix_trace_pow`).
- [DoubleMomentum.lean](Papers/arxiv_2402_19096/DoubleMomentum.lean) — Double-momentum projectors `doubleMomentumProj`, `t`-fold sector eigenproperty at dual-unitarity (`sffTransferMatrix_dualUnitary_hasEigenvalue_one`), sector expectation identities, and the resolvent complement trace reduction (`resolvent_complement_expectation_eq`).
- [CatalanCombinatorics.lean](Papers/arxiv_2402_19096/CatalanCombinatorics.lean) — Perturbative term count `pertTermCount` (`𝒩_n = C_{n-1}`), explicit recurrence, Catalan bijection (`pertTermCount_eq_catalan`), generating-function series bound (`catalan_bound_of_exp_decay`), and composition-term combinatorics (`compTermCount`).
- [JordanSFF.lean](Papers/arxiv_2402_19096/JordanSFF.lean) — Jordan normal form trace-power decomposition (`trace_pow_sub_leading_norm_le`) and unit-eigenvalue perturbation sensitivity via Jordan blocks.
- [PerturbationTheory.lean](Papers/arxiv_2402_19096/PerturbationTheory.lean) — Projected resolvent `projectedResolvent`, recursive dressed perturbation theory (`pertVal`, `pertVec`, `pertOrderRecurrence`), uniqueness (`perturbation_coeffs_unique`), symbolic expansion (`pertSymbol`, conservation laws), and exponential decay (`pertVal_bound_of_assumption2`, `pertSeries_exp_decay`) under Assumption 2 (`PertSymbolDecayBound`).
- [TransferChannel.lean](Papers/arxiv_2402_19096/TransferChannel.lean) — Unitality, contractive $L^2$-norm property, and CP channel estimates for brickwork transfer operators.
- [MinimalModel.lean](Papers/arxiv_2402_19096/MinimalModel.lean) — Minimal-model special gates (`minimalGate_pi_div_four_eq_one`, `swapGate`, `twoQubitGate_pi_div_four_eq_swap`), Gaussian disorder ensemble (`minimalDisorderMeasure`, `minimalDisorderU`, `minimalDisorderV`), 4-factor maximal-disorder limit (`disorderChannel_minimalModel_eq_prod`, `tendsto_disorderChannel_minimalModel_eq_model2` for `eq:model2`), and computational-basis action of `minimalDisorderProj t 0 2` (Appendix C).
- [FoldedBoundary.lean](Papers/arxiv_2402_19096/FoldedBoundary.lean) — Shift-trace overlap identities (`2^{2 \gcd(t,\tau)}`), repaired remainder bound (`sum_gcd_shift_trace_le`), folded Bell state `circVec`, boundary matrices `leftBoundaryMat`, `rightBoundaryMat`, `cornerBoundaryMat`, and folded transfer matrices `foldedTransferBZero`, `foldedTransferBTau`.
- [FoldedTransfer.lean](Papers/arxiv_2402_19096/FoldedTransfer.lean) — Trace identities equating `cellSpaceTransfer` expectations (`⟨1 | T_{cell}^n | 1⟩`, `⟨1 | T_{cell}^n | \Pi_{2t}^{2\tau}⟩`) with `2^{2t} tr(\mathcal{B}_{n, 0}^t)` and `2^{2t} tr(\mathcal{B}_{n, \tau}^t)` (Sec. 5).
- [BoundaryIsometries.lean](Papers/arxiv_2402_19096/BoundaryIsometries.lean) — Left/right non-integrability conditions (`SatisfiesLeftCondition`, `SatisfiesRightCondition`), Pythagorean contraction bounds and isometric characterizations of `leftBoundaryMat`, `rightBoundaryMat`, and `cornerBoundaryMat`, and the Appendix B product-unitary factorization `b₀ ⊗ a₀†`.
- [WireFactorization.lean](Papers/arxiv_2402_19096/WireFactorization.lean) — Multi-wire tensor-reindexing calculus (`kronReindex`), single- and two-wire lifted operators (`lift1`, `lift2`, `liftTail`, `FixesWire`), and disjoint list-product factorizations for `foldedLayerV0`, `foldedLayerW0`, `foldedLayerVTau`, and `foldedLayerWTau`.
- [WirePeeling.lean](Papers/arxiv_2402_19096/WirePeeling.lean) — Multi-site wire-peeling induction reducing long folded transfer contractions down to boundary-condition invariants (`SatisfiesLeftCondition`, `SatisfiesRightCondition`).
- [FoldedSpectralBounds.lean](Papers/arxiv_2402_19096/FoldedSpectralBounds.lean) — Sub-unit spectral radius and exponential trace decay (`foldedTransferBZero_trace_pow_exp_decay`, `foldedTransferBTau_trace_pow_exp_decay`) when left/right invariance conditions fail, plus the `minimalGate` chaotic/localization classification (`minimalGate_fails_left_right_condition` when `cos(2ε₁) ≠ 0` and `cos(2ε₂) ≠ 0`, and `minimalGate_pi_div_four_satisfiesLeftRight`).
- [MomentumSectorEval.lean](Papers/arxiv_2402_19096/MomentumSectorEval.lean) — Appendix C two-site shift period theory (`twoSitePeriod`), orbit basis states `orbitBasisState`, matrix-element diagonalization of `cellSpaceTransfer`, and trace evaluation across momentum sectors.
- [FoldedDisorderExpectation.lean](Papers/arxiv_2402_19096/FoldedDisorderExpectation.lean) — Exact disorder-averaged `(0, 0)`-sector folded-transfer expectation formulas (`sffChain_zero_expectation_eq_folded_ratio`, `sffCell_zero_expectation_eq_folded_ratio`) over `μ^{\otimes 4n}` via `leftDisorderOp` invariance and `Measure.pi` Fubini factorization, plus the deterministic specialization `cellChain_zero_expectation_eq_folded_ratio`.
- [StructuralStability.lean](Papers/arxiv_2402_19096/StructuralStability.lean) — Unit-normalized sector states `unitDoubleMomentumState`, Assumption 1 (`NoLeadingEigenvalueCrossing`), end-to-end Sec. 4 structural stability theorems (`leadingEigenvalue_exp_close_to_one`, `structural_stability_sff_ramp`, `structural_stability_spectralFormFactor_ramp`), Sec. 5 biorthogonal resolvent decomposition with nilpotent Jordan blocks (`projectedResolvent_eq_biorthogonal_sum`, `projectedResolvent_eq_biorthogonal_sum_with_nilpotent`), single-mode truncation error (`pertSymbol_single_truncation_err`), space-time folded decay synthesis (`perturbation_resolvent_shift_decay` for disorder-averaged `sffTransferMatrix`, `cellSpaceTransfer_resolvent_shift_decay` for deterministic `cellSpaceTransfer`, `minimalGate_chaotic_folded_decay`), and `π / 4` localization breakdown (`minimalGate_pi_div_four_folded_growth`).
- [JointWitnesses.lean](Papers/arxiv_2402_19096/JointWitnesses.lean) — Explicit non-degenerate joint non-vacuity witnesses on a non-commuting `3 × 3` transfer-matrix family and on `n = 2, t = 2` minimal-model Floquet gates under a nontrivial `Bool` disorder measure.
- [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean) — Machine-checked counterexamples and convention checks for the mathematical errata documented in `arXiv:2402.19096v2`.

## Scope and Assumptions

- Every result is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The main Sec. 4 structural stability theorems (`leadingEigenvalue_exp_close_to_one`, `structural_stability_sff_ramp`, `structural_stability_spectralFormFactor_ramp`) take the paper's explicit analytical assumptions — Assumption 1 (`NoLeadingEigenvalueCrossing`: no leading eigenvalue crossing and sub-leading Jordan spectral gap `r < 1`) and Assumption 2 (`PertSymbolDecayBound`: exponential decay of perturbative expectation symbols) — directly as hypotheses, matching the source paper's conditional theorem structure.
- The tensor-network circuit and transfer-matrix diagrams (Figs. 1–2 and Fig. 10) correspond directly to the formalized brickwork and folded-transfer definitions, whereas numerical exact-diagonalization, Arnoldi, power-method, and Monte Carlo plots/tables (Figs. 3–9, Figs. 11–14, and Table 1) are illustrative numerical experiments rather than mathematical theorems and are not formalized; all mathematical definitions, lemmas, propositions, and analytical arguments in Sections 2–5 and Appendices A–C are formalized faithfully.
- Where the source preprint contains local typographical omissions, off-by-one indices, or over-strong intermediate inequalities, the Lean statements prove the mathematically sound sharp form and record explicit verified counterexamples to the unamended text in [Formalization Notes](#formalization-notes) and [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).

## Source & Attribution

- **Title**: *Structural Stability Hypothesis of Dual Unitary Quantum Chaos*
- **Author(s)**: Jonathon Riddell, Curt von Keyserlingk, Tomaž Prosen, Bruno Bertini
- **Copyright**: Copyright © 2024 Jonathon Riddell, Curt von Keyserlingk, Tomaž Prosen, Bruno Bertini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.19096 (`arXiv:2402.19096v2`); DOI: https://doi.org/10.1103/PhysRevResearch.6.033226; Phys. Rev. Research 6, 033226 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records localized mathematical errata and convention checks relative to `arxiv_2.tex` (`arXiv:2402.19096v2`, *"Structural Stability Hypothesis of Dual Unitary Quantum Chaos"* by Jonathon Riddell, Curt von Keyserlingk, Tomaž Prosen, and Bruno Bertini). Each entry gives the manuscript location, a verified check or counterexample in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean), and the sharp formulation adopted in the formalization.

1. **Sec. 2.2, Eq. (`eq:SFFTM2`) — Complex conjugation convention in `\mathcal{O}`**
   - *Source statement*: In `arXiv:2402.19096v2`, `\mathcal{O}` is written with `u_x^*` on the first factor and `(1 \otimes v_x^T) \otimes_r (1 \otimes v_x^\dagger)` on the second (where `v_x^\dagger = (v_x^T)^*`), matching entrywise complex conjugation `conjMat` under vectorization `(A \otimes B) |X\rangle = |A X B^T\rangle` (an earlier preprint version wrote `u_x^\dagger`).
   - *Verification*: `erratum_eq_SFFTM2_disorderChannel_dag_vs_conj` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean) verifies that using `U_L \otimes U_L^\dagger` instead of `U_L \otimes U_L^*` fails to fix `|\mathbb{1}\rangle` (mapping it to `-|\mathbb{1}\rangle` for `t = 1`, `v = \mathbb{1}`, and `u = \sigma^{(2)}`), whereas `disorderChannel` in [Defs.lean](Papers/arxiv_2402_19096/Defs.lean) using `conjMat` fixes `|\mathbb{1}\rangle` as proved in [DoubleMomentum.lean](Papers/arxiv_2402_19096/DoubleMomentum.lean).

2. **Sec. 2.2 (following Eq. `eq:doubletranslation`) — Unconjugated right tensor factor in `(ν, ν')` sector projector**
   - *Source statement*: The projector onto double-momentum sector `(ν, ν')` is written `Y^{(ν)} \otimes Y^{(ν')}`.
   - *Issue*: Because `|X\rangle = \mathrm{opToState}(X)` flips the right factor by transposition (`(A \otimes B)|X\rangle = |AXB^T\rangle`), `Y^{(ν)} \otimes Y^{(ν')}` annihilates `|Y^{(ν)}\rangle` whenever `ν \not\equiv -ν' \pmod{t}` (for instance, `t = 3`, `ν = ν' = 1`).
   - *Counterexample*: `erratum_line720_sector_projector_unconjugated` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
   - *Repair*: Define `sectorProj t ν ν' = doubleMomentumProj t ν ⊗ₖ conjMat (doubleMomentumProj t ν')` in [StructuralStability.lean](Papers/arxiv_2402_19096/StructuralStability.lean).

3. **Sec. 2.3 (following Eq. `eq:epsdef`, Uhlmann fidelity) — Missing outer parentheses in Uhlmann fidelity**
   - *Source statement*: Prints `F(\rho_\infty, \rho_{\tilde{U}}) = \mathrm{tr}|\sqrt{\rho_\infty}\sqrt{\rho_{\tilde{U}}}|^2`.
   - *Issue*: Squaring inside the trace yields `\mathrm{tr}(\rho_\infty^2) = 1/4` at the dual-unitary point `\varepsilon_1 = \varepsilon_2 = 0` (`\rho_{\tilde{U}} = \rho_\infty = \mathbb{1}/4`), whereas the Uhlmann fidelity is `1`.
   - *Counterexample*: `erratum_line784_fidelity_missing_parens` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
   - *Repair*: Formalize `uhlmannFidelity` in [Defs.lean](Papers/arxiv_2402_19096/Defs.lean) and [TwoQubitFidelity.lean](Papers/arxiv_2402_19096/TwoQubitFidelity.lean) as `(\mathrm{tr}|\sqrt{\rho}\sqrt{\sigma}|)^2`.

4. **Sec. 4, Eq. (`eq:lambda1`) — `[0]` instead of `[]` in fifth-order expansion**
   - *Source statement*: The fifth-order formula for `\lambda^{(5)}` includes the term `+ 2[0][1][3]`.
   - *Issue*: Evaluating both sides on an explicit `2 × 2` system (`Tbar = !![1, 1; 1, 0]`, `G = !![0, 0; 0, 1/2]`, `e_0 = ![1, 0]`) yields a nonzero discrepancy `-1/8`, because the expectation symbol of order `0` is `[] = \langle e_0 | \bar{T}_\epsilon | e_0 \rangle` rather than `[0] = \langle e_0 | \bar{T}_\epsilon G^0 \bar{T}_\epsilon | e_0 \rangle = \langle e_0 | \bar{T}_\epsilon^2 | e_0 \rangle`.
   - *Counterexample*: `erratum_eq_lambda1_order5_zero_symbol` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
   - *Repair*: `pertVal_five` in [PerturbationTheory.lean](Papers/arxiv_2402_19096/PerturbationTheory.lean) proves the exact fifth-order identity with `2 [] [1] [3]`.

5. **Sec. 4, Eq. (`eq:perturbativesymbols`) and following constraint — Inner sum limit `p_q` instead of `p_i`**
   - *Source statement*: Prints `\sum_{i=1}^q \sum_{j=1}^{p_q} k_{ij}`.
   - *Issue*: Fixing the upper limit of every inner sum to the last block length `p_q` miscounts whenever blocks have unequal lengths (e.g., `q = 2`, `p_1 = 2`, `p_2 = 1` gives `2` instead of `3`).
   - *Counterexample*: `erratum_line1016_1030_p_q_index` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
   - *Repair*: Index inner block sums over `p_i` and track total weights across individual blocks directly in `PerturbationTheory.lean` (`pertScalarTerms_spec`).

6. **Sec. 4, Eq. (`eq:lambdanboundmod`) — Missing hypotheses `t_0 \le t` and `0 \le \gamma`**
   - *Source statement*: Asserts `|\lambda^{(n)}| \le e^{-\alpha - \beta(t - t_0)} e^{(\alpha + \gamma)n} \mathcal{N}_n` without requiring `t_0 \le t` or `0 \le \gamma` (assuming only Assumption 2 and `0 \le \beta`).
   - *Issue*: Passing from products of `m \ge 1` symbols with factor `e^{-m\beta(t - t_0)}` to `e^{-\beta(t - t_0)}` requires `e^{-\beta(t - t_0)} \le 1` (`t_0 \le t` when `0 \le \beta`), and bounding `e^{\gamma \sum_i (p_i + 1)}` with `\sum_i (p_i + 1) \le n` requires `0 \le \gamma`. Counterexamples violate the bound at `n = 3` when `t = 0 < 1 = t_0` or when `\gamma = -1 < 0`.
   - *Counterexample*: `erratum_eq_lambdanboundmod_missing_hypotheses` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
   - *Repair*: Require `0 \le \beta`, `0 \le \gamma`, and `t_0 \le t` in `pertVal_bound_of_assumption2`, `pertSeries_exp_decay`, `leadingEigenvalue_exp_close_to_one`, and `structural_stability_sff_ramp`.

7. **Sec. 4 (following Eq. `eq:Nkalt`) — Misstated Catalan value `\mathcal{N}_3 = 3`**
   - *Source statement*: Prose states `\mathcal{N}_3 = 3`.
   - *Issue*: By Eq. (`eq:lambdaxn`) and `pertTermCount_eq_catalan`, `\mathcal{N}_n = \mathcal{C}_{n-1}`, so `\mathcal{N}_3 = \mathcal{C}_2 = 2 \neq 3`.
   - *Counterexample*: `erratum_line1069_N3_eq_two` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
   - *Repair*: Formalize `\mathcal{N}_n = \mathcal{C}_{n-1}` in [CatalanCombinatorics.lean](Papers/arxiv_2402_19096/CatalanCombinatorics.lean) (`pertTermCount_three : pertTermCount 3 = 2`).

8. **Sec. 5 (following Eq. `eq:expansionterm`) — Shift-overlap sum exceeds `2^t` for even `t \ge 4`**
   - *Source statement*: Claims `\sum_{\tau=1}^{t-1} 2^{2\gcd(t,\tau)} \le 2^t`.
   - *Issue*: For every even `t = 2k \ge 4`, the single term `\tau = k` already contributes `2^{2k} = 2^t`, and `\tau = 1` contributes `4`, so the sum strictly exceeds `2^t` (e.g., at `t = 4` the sum is `24 > 16`).
   - *Counterexample*: `erratum_line1217_gcd_sum_exceeds_two_pow` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
   - *Repair*: Prove the sharp uniform bound `\sum_{\tau=1}^{t-1} 2^{2\gcd(t,\tau)} \le (t - 1) 2^t` (`sum_gcd_shift_trace_le` in [FoldedBoundary.lean](Papers/arxiv_2402_19096/FoldedBoundary.lean)), yielding `2^{-2t}\sum_{\tau=1}^{t-1} 2^{2\gcd(t,\tau)} \le (t - 1) 2^{-t}` in `perturbation_resolvent_shift_decay` ([StructuralStability.lean](Papers/arxiv_2402_19096/StructuralStability.lean)), which still decays exponentially in `t`.

9. **Sec. 5, Eq. (`eq:TtoB`) and `\mathcal{B}_{n,\tau}` trace identities — Missing `2^{2t}` normalization factor**
   - *Source statement*: Equates `cellSpaceTransfer` boundary expectations directly to `\mathrm{tr}(\mathcal{B}_{n, 0}^t)` and `\mathrm{tr}(\mathcal{B}_{n, \tau}^t)` without the factor `2^{2t}`.
   - *Issue*: Because `|\mathbb{1}\rangle` has norm-squared `2^{2t}` while `|\circ\rangle^{\otimes(2n-1)}` is unit-normalized, at `t = 1, n = 1` with `V = W = \mathrm{SWAP}` we have `\mathrm{tr}(\mathcal{B}_{1,0}) = \mathrm{tr}(\mathcal{B}_{1,1}) = 1` while the `cellSpaceTransfer` matrix elements both equal `4 = 2^2`.
   - *Counterexample*: `erratum_eq_TtoB_missing_factor` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
   - *Repair*: Include the exact `2^{2t}` factor in `cellSpaceTransfer_eq_foldedTransferBZero` and `cellSpaceTransfer_eq_foldedTransferBTau` ([FoldedTransfer.lean](Papers/arxiv_2402_19096/FoldedTransfer.lean)); note that this factor cancels in the normalized expectation ratio `cellChain_zero_expectation_eq_folded_ratio`.

10. **Sec. 5, Eqs. (`eq:leftcondition`)–(`eq:rightcondition`) — Missing non-scalar condition `a \neq c\,\mathbb{1}`**
    - *Source statement*: Characterizes boundary-condition violations via the non-existence of unitaries `a, b` with `U(\mathbb{1} \otimes a)U^\dagger = b \otimes \mathbb{1}` (and left counterpart) without forbidding `a` from being a scalar multiple of the identity.
    - *Issue*: Taking `a = b = \mathbb{1}` satisfies `U(\mathbb{1} \otimes \mathbb{1})U^\dagger = \mathbb{1} \otimes \mathbb{1}` trivially for every unitary gate `U`, including chaotic `minimalGate 0.1 0.2`.
    - *Counterexample*: `erratum_eq_leftRightCondition_missing_nonscalar` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
    - *Repair*: Require `∀ c : ℂ, a ≠ c • 1` in `SatisfiesLeftCondition` and `SatisfiesRightCondition` ([BoundaryIsometries.lean](Papers/arxiv_2402_19096/BoundaryIsometries.lean)).

11. **Appendix B (`app:proofBtau`) — `U_n = \mathbb{1} \otimes a^\dagger` instead of `b_0 \otimes a_0^\dagger`**
    - *Source statement*: Claims that `U_n (\mathbb{1} \otimes a) = b \otimes \mathbb{1}` with `b = \frac{1}{2}\mathrm{tr}_2[U_n (\mathbb{1} \otimes a)]` forces `U_n = \mathbb{1} \otimes a^\dagger`.
    - *Issue*: Taking `U_n = X \otimes Z`, `a = Z`, `b = X` gives `U_n (\mathbb{1} \otimes a) = X \otimes \mathbb{1} = b \otimes \mathbb{1}` and `\frac{1}{2}\mathrm{tr}_2(X \otimes \mathbb{1}) = X = b`, yet `U_n \neq \mathbb{1} \otimes x` for all `x`.
    - *Counterexample*: `erratum_appB_line1698_tensor_product_gate` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
    - *Repair*: Deduce the general product factorization `U_n = b_0 \otimes a_0^\dagger` in [BoundaryIsometries.lean](Papers/arxiv_2402_19096/BoundaryIsometries.lean) and [FoldedSpectralBounds.lean](Papers/arxiv_2402_19096/FoldedSpectralBounds.lean), which preserves the invariant-subspace contradiction in Appendix B (`SatisfiesRightCondition` / `SatisfiesLeftCondition`).

12. **Appendix C (`sec:doublemoneta`) — "Integer multiples of `t`" vs. divisors of `t`**
    - *Source statement*: Prose states that the minimal shift periods `L_f` are integer multiples of `t`.
    - *Issue*: Since two-site shifts generate an action of `\mathbb{Z}/t\mathbb{Z}` on bitstrings of length `2t`, minimal periods `L_f` are positive divisors of `t` rather than multiples of `t` (for `t = 4`, periods `1` and `2` occur and `4` does not divide `1` or `2`).
    - *Counterexample*: `erratum_appC_line1713_period_divides_t` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
    - *Repair*: Prove `twoSitePeriod_dvd_t : twoSitePeriod t f ∣ t` in [MomentumSectorEval.lean](Papers/arxiv_2402_19096/MomentumSectorEval.lean).

13. **Appendix C (`sec:doublemoneta`) — Off-by-one upper bound `\prod_{j=0}^t` in factorized product**
    - *Source statement*: Prints the spatial-site product in the transfer matrix element as `\prod_{j=0}^t` (`t + 1` factors).
    - *Issue*: There are `t` spatial two-qubit blocks (`j = 0, \dots, t - 1`). At `t = 1` with `U = i \mathbb{1}`, the `1`-factor product gives `i` whereas the `(1 + 1)`-factor product gives `-1 \neq i`.
    - *Counterexample*: `erratum_appC_line1737_off_by_one_product` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
    - *Repair*: Formalize the `Fin t` product (`j = 0, \dots, t - 1`) in [MomentumSectorEval.lean](Papers/arxiv_2402_19096/MomentumSectorEval.lean).

14. **Appendix C (`sec:doublemoneta`) — Undefined index `l` and missing sign negation on conjugate leg**
    - *Source statement*: Prints `\tilde{\mathbb{U}}_o^{(l)\dagger}` with undefined index `l` in the doubled momentum sector `(ν, ν')`.
    - *Issue*: On the conjugate sector `Y^{(ν')*}`, the two-site shift operator acts with eigenvalue `\exp(-2\pi i ν' / t)` (corresponding to sector `-ν' \bmod t`) rather than `\exp(+2\pi i ν' / t)`. At `t = 3`, `ν = 0`, `ν' = 1`, `A = \Pi_6^2`, `(A \otimes A^*)` has eigenvalue `\exp(-2\pi i / 3) \neq \exp(2\pi i / 3)`.
    - *Counterexample*: `erratum_appC_line1751_undefined_index_l` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
    - *Repair*: Use the negated conjugate sector index `-ν'` in [MomentumSectorEval.lean](Papers/arxiv_2402_19096/MomentumSectorEval.lean).

15. **Sec. 5 (`sec:discussion`, minimal-model non-integrability) — Measure-zero claim fails on the Case I / `\cos(2\epsilon_i) = 0` lines**
    - *Source statement*: States unconditionally that for `(\epsilon_1, \epsilon_2) \neq (\pi/4, \pi/4)`, the gates fulfilling Eqs. (`eq:leftcondition`) and (`eq:rightcondition`) have measure zero in the disorder average.
    - *Issue*: Whenever `\cos(2\epsilon_1) = 0` or `\cos(2\epsilon_2) = 0` — including the Case I endpoint `(\epsilon_1, \epsilon_2) = (\pi/4, 0) \neq (\pi/4, \pi/4)` — `U(\epsilon_1, \epsilon_2)` commutes with both `1 \otimes \sigma^{(2)}` and `\sigma^{(2)} \otimes 1`. By unitary single-qubit invariance, `U(\pi/4, 0)(u \otimes v)` satisfies both `SatisfiesLeftCondition` and `SatisfiesRightCondition` for **every** `(u, v) \in U(2) \times U(2)` (measure `1`, not `0`). Moreover, at `u = v = 1`, `\mathcal{B}_{1,0}` and `\mathcal{B}_{1,1}` are rank-2 orthogonal projectors of trace `2` for all `t \ge 1`, breaking the exponential decay assertions `eq:Bt` and `eq:Btaut`.
    - *Counterexample*: `erratum_line1461_minimalGate_caseI_endpoint` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
    - *Repair*: Explicitly require `\cos(2\epsilon_1) \neq 0` and `\cos(2\epsilon_2) \neq 0` in `minimalGate_fails_left_right_condition` ([FoldedSpectralBounds.lean](Papers/arxiv_2402_19096/FoldedSpectralBounds.lean)) and `minimalGate_chaotic_folded_decay` ([StructuralStability.lean](Papers/arxiv_2402_19096/StructuralStability.lean)).

16. **Sec. 4, Eq. (`eq:perturbativesymbols`) — Monomial sign `(-1)^{q+1}` omits empty symbols `[]`**
    - *Source statement*: Prints the sign of each symbolic perturbation monomial as `(-1)^{q+1}`, where `q` counts the non-empty symbols `[k_{m1}, \dots, k_{m p_m}]`.
    - *Issue*: Each empty symbol `[]` contributes an additional `-1` factor from the recursive subtraction in `\lambda^{(n)}`, so the true sign is `(-1)^{q + m + 1}` where `m` is the number of empty factors `[]` (`m = n - \sum_{i=1}^q (p_i + 1)`). Already at `n = 3` (`\lambda^{(3)} = [1, 1] - [] [2]`, Eq. `eq:lambda1`), the monomial `- [] [2]` has `q = 1` non-empty factor and `m = 1` empty factor, so `(-1)^{1+1} = +1 \neq -1`, yielding `1/4 \neq -1/4` on explicit `2 \times 2` matrices.
    - *Counterexample*: `erratum_eq_perturbativesymbols_sign` in [ErrataCounterexamples.lean](Papers/arxiv_2402_19096/ErrataCounterexamples.lean).
    - *Repair*: `pertTermsPair` and `pertScalarTerms` in [PerturbationTheory.lean](Papers/arxiv_2402_19096/PerturbationTheory.lean) track the exact recursive monomial sign `(-1)^{q+m+1}`, agreeing with `pertVal_eq_scalarTerms_sum` and `pertVal_one`–`pertVal_five`.

*(Clarification on Sec. 5, Eqs. `eq:appn2` & `eq:ntermfinal`: In the informal approximation substituting `\mathcal{Q}(T_0/\lambda_1)^\ell` for the leading mode projector, the text writes `\lambda_1^{-1}` in `eq:appn2` and `\lambda_1^{-2}` in `eq:ntermfinal` rather than `\lambda_1^{-\ell}`; because the exact algebraic equality in `eq:appn2` holds independently of that heuristic prefactor, [DoubleMomentum.lean](Papers/arxiv_2402_19096/DoubleMomentum.lean), [FoldedDisorderExpectation.lean](Papers/arxiv_2402_19096/FoldedDisorderExpectation.lean), and [StructuralStability.lean](Papers/arxiv_2402_19096/StructuralStability.lean) prove the exact `T_0^\ell` resolvent-complement expectation identity directly.)*
