# Formalization of Bhat–Bassi–Ranka–Isborn (`arXiv:2403.15596v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *Incorporating memory into propagation of
1-electron reduced density matrices* (`arXiv:2403.15596v4`, published revision
`mainREVISED.tex`, *Journal of Mathematical Physics* 2025-02-01, DOI
`10.1063/5.0223327`).

## Source & Attribution

- **Title**: *Incorporating memory into propagation of 1-electron reduced density matrices*
- **Author(s)**: Harish S. Bhat, Hardeep Bassi, Karnamohit Ranka, Christine M. Isborn
- **Copyright**: Copyright © 2025 Harish S. Bhat, Hardeep Bassi, Karnamohit Ranka, Christine M. Isborn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.15596 (`arXiv:2403.15596v4`); DOI: https://doi.org/10.1063/5.0223327; *Journal of Mathematical Physics* (2025-02-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate derivations, propositions, and theorems in
`mainREVISED.tex` (Sections 1–6 and Appendices A–D) are formalized
and verified **under standard Lean axioms**, with zero external axioms and zero `sorry`s.

- Four minor statement discrepancies in the source (Proposition 1 `Bten`, `eqn:Btendef`,
  Proposition 5 `identzero`, and Appendix C trace shifts/indexing) are accompanied by formal
  counterexample theorems and repaired general formulations in `Papers.arxiv_2403_15596` that
  preserve all downstream results (see `## Formalization Notes` below).
- Empirical TDCI/JAX/CuPy molecular simulation plots for `H₂` and `HeH⁺` (Section 5 and Figures
  1–7) are computational experiments outside the deductive theorem set; their underlying error
  metrics (`rdmRMSE`, `rdmMAE`, `linearResidual`), non-unitary 1RDM spectral obstruction
  (Figure 1 / `fig:1rdmtrace`), and `a₁ ≡ 0` zero-pattern rank reduction (Figure 2 /
  `fig:heh+_sto-3g_td_coeffs`) are verified in full generality and instantiated jointly on a
  concrete non-degenerate 3D Gaussian–Hermite two-electron molecular system in `MolecularWitness.lean`.

## Formalization Notes

Four localized statement discrepancies in `mainREVISED.tex`
(`arXiv:2403.15596v4`) admit concrete counterexamples as literally stated, together with sharp
repairs that leave all downstream theorems (including Theorem 1 `constanttrace`, Proposition 6
`Qpropsymm`, and Appendix C memoryless 1-electron propagation) completely intact:

1. **Proposition 1 (`Bten`, `eqn:radred4`, `mainREVISED.tex:499–516`, `arXiv:2403.15596v4`)**:
   For `q ≠ q'`, the proposition statement asserts unconditionally that there exist spin-orbital
   indices `a ≠ a'` and an integer `Z` such that
   `((ψ^SL_{i(q)} (ψ^SL_{i(q')})^*)_1) = ((-1)^Z / N) φ_{⌈a/2⌉} φ_{⌈a'/2⌉}^*`.
   As the paper's own proof in Appendix A.1 (`sect:proofBten`, `mainREVISED.tex:917–918, 928`)
   explains, the marginalized outer product vanishes identically whenever `i(q)` and `i(q')`
   differ in two or more spin-orbitals or in a single spin-orbital with opposite spin parity.
   - *Counterexamples (`ReducedDensity.lean`)*: `Papers.arxiv_2403_15596.bten_erratum_caseII_counterexample`
     (a.e. form for any `K ≥ 2` and any orthonormal spatial and spin bases) and
     `Papers.arxiv_2403_15596.bten_erratum_caseII_counterexample_pointwise` using `{0, 1}` and
     `{2, 3}` (`erratumPair0`, `erratumPair1`).
   - *Repair*: `marginalKernel_slaterDet_self`, `marginalKernel_slaterDet_single_exc`, and
     `marginalKernel_slaterDet_eq_zero`, unified via `slaterMarginalCoeff` in
     `bTensor_eq_sum_slater`.

2. **Single-integral formula for the `B` tensor (`eqn:Btendef`, `mainREVISED.tex:488`; Appendix B, `mainREVISED.tex:1045–1047`, `arXiv:2403.15596v4`)**:
   `B_{k,ℓ,b,c}` is written literally as a single spatial integral
   `N ∫ \overline{φ_b(r)} (Ψ_k^{CI} (Ψ_ℓ^{CI})^*)_1(r) φ_c(r) dr`, whereas the pair-density
   operator `eqn:pairdenop` (`mainREVISED.tex:474`) is an integral operator with bivariate kernel
   `ρ(r, r', t)` whose matrix element `⟨φ_b, Q_t φ_c⟩` (`eqn:rdmdef`, `mainREVISED.tex:487`)
   induces the double spatial integral
   `N ∫∫ \overline{φ_b(r)} (Ψ_k^{CI} (Ψ_ℓ^{CI})^*)_1(r, r') φ_c(r') dr' dr`.
   - *Counterexample (`ReducedDensity.lean`)*: `Papers.arxiv_2403_15596.bten_erratum_single_integral_counterexample`
     constructs the orthonormal 2-point Hadamard spatial basis on `(Fin 2, Measure.count)` where
     the double spatial integral gives `bTensor ... 0 0 0 0 = 1`, whereas the literal single spatial
     integral evaluates to `1/2 ≠ 1`.
   - *Repair*: `marginalKernel`, `bTensor`, `rdmMatrix_eq_rdmOfP`, and `sum_diag_bTensor_eq` use
     the bivariate kernel and double spatial integral, preserving Theorem 1 (`constanttrace`) and
     all downstream results.

3. **Proposition 5 (`identzero`, `eqn:bigsys4`, `mainREVISED.tex:619–627, 1000–1003`, `arXiv:2403.15596v4`)**:
   Building on Proposition 4 (`traceconstr`, which eliminates the `N_C`-th diagonal coordinate
   `x_{N_C}`), Proposition 5 states that if `D` entries of `P(t)` are known a priori to be zero,
   deleting the `D` corresponding columns from `M'(t)` yields an equivalent reduced system
   `M''(t) x_-(t) = b_ℓ(t)` of width `N_C^2 - 1 - D`. Two conditions are needed for exact
   equivalence: (a) the eliminated trace pivot `p₀` must not belong to the known-zero diagonal set
   (`p₀ ∉ pat.zeroDiag`), since otherwise eliminating both `p₀` and all zero entries drops `p₀`
   inconsistently; and (b) by Hermiticity (`P_{a,b} = \overline{P_{b,a}}`), an off-diagonal zero
   `P_{a,b} = 0` (`a < b`) forces `P_{b,a} = 0`, removing two real coordinates (`Re P_{a,b}` and
   `Im P_{a,b}`) rather than one (`D = 1`).
   - *Counterexamples (`HermitianBasis.lean`)*:
     `Papers.arxiv_2403_15596.identzero_erratum_last_diag_zero_counterexample` (`N_C = 2`,
     `P = diag(1, 0)`, `p₀ = Fin.last 1`, `D = 3`, giving a solvable Proposition 4 system yet an
     inconsistent `0`-column system `2^2 - 1 - 3 = 0` with `traceShiftRHS M p₀ q ≠ 0`); and
     `Papers.arxiv_2403_15596.identzero_erratum_single_offdiag_counterexample` (`N_C = 2`,
     `P 0 1 = 0` forces `P 1 0 = 0` and `Module.finrank ℝ zeroOffDiagTraceZeroSubmodule = 1 ≠ 2`).
   - *Repair*: `HermitianZeroPattern` tracks `zeroDiag : Finset (Fin N_C)` and upper-triangular
     `zeroOff : Finset (UpperTriPair N_C)` with `numZeroEntries = #zeroDiag + 2 * #zeroOff`, and
     `identzero_equiv` / `identzero_exists_equiv` include `hp₀ : p₀ ∉ pat.zeroDiag`.

4. **Appendix C trace shift and index ordering (`mainREVISED.tex:1090, 1212–1257, 1323, 1363–1372`, `arXiv:2403.15596v4`)**:
   For the opposite-spin paired `N = 2` basis, Appendix C writes
   `\widetilde{\mathscr{B}}^+ \mathrm{vec}(4 W + 4 I) = \mathrm{vec}(W \otimes I + I \otimes W)`
   and `\widetilde{\mathscr{B}} \mathrm{vec}(W \otimes I + I \otimes W) = \mathrm{vec}(4 W + 4 I)`
   (`eqn:bplus`, `eqn:baction` for `K = 2`) with `\widetilde{Q}(t) = Q(t)/4 - I` (`eqn:Qtilde`),
   and similarly `8 W + 4 I` with `\widetilde{Q}(t) = Q(t)/8 - I/2` for `K = 4` (`eqn:newBBplus`).
   In general, for any `K × K` matrix `W`,
   `\widetilde{\mathscr{B}} \mathrm{vec}(W \otimes I + I \otimes W) = \mathrm{vec}(2K \, W + 2 \operatorname{trace}(W) \, I)`,
   so the literal `4 I` shift requires `\operatorname{trace}(W) = 2`. Using the universal shift
   `\widetilde{Q} = (Q - (\operatorname{trace}(Q) / (2K)) I) / (2K)` preserves
   `Q = (2K)\widetilde{Q} + 2 \operatorname{trace}(\widetilde{Q}) I` and all downstream propagation
   theorems (`eqn:Qpropderived`, `eqn:appendixQLVN`). Additionally, `mainREVISED.tex:1090` swaps
   `\mathbf{i}(2)` and `\mathbf{i}(3)` relative to `mainREVISED.tex:1095–1096, 1125–1130, 1203–1208`,
   and `mainREVISED.tex:1212–1246` reverses off-diagonal `(q, q')` / `(b, c)` blocks relative to
   column-major `\operatorname{vec}`.
   - *Counterexamples (`OneElectron.lean`)*:
     `Papers.arxiv_2403_15596.appC_sto3g_erratum_counterexample` (`W = E_{00}`, `K = 2`,
     forward `(0, 0)` entry `6 ≠ 8` and inverse `((0, 0), (0, 0))` entry `5/2 ≠ 2`) and
     `Papers.arxiv_2403_15596.appC_631g_erratum_counterexample` (`W = E_{00}`, `K = 4`,
     forward `(0, 0)` entry `10 ≠ 12` and inverse `((0, 0), (0, 0))` entry `9/4 ≠ 2`).
   - *Repair (`OneElectronBase.lean`, `OneElectron.lean`)*: `pairedScriptBMatrix_mulVec_kronSum`,
     `pairedScriptBPinv_mulVec_kronSum`, `pairedScriptBPinv_mulVec_vecCol`,
     `oneElectron_qprop_memoryless`, `oneElectron_qprop_memoryless_sto3g`,
     `oneElectron_qprop_memoryless_631g`, and `oneElectron_hasDerivAt_rdmOfP_lvn`.

## Module Architecture

Every declaration lives strictly inside `namespace Papers.arxiv_2403_15596`, exported through
`Papers/arxiv_2403_15596.lean`:

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `LinearDelay.lean` | §2–§2.1 (`eqn:motivlinsys`–`eqn:motivlinsys3`, `eqn:Mdef`, `eqn:Mdef2`) | `reduced_one_step`, `backwardUnitaryProd`, `backwardInvProd`, `delayObsVec`, `delaySysMatrix`, `delayObsVec_eq_delaySysMatrix_mulVec`, `pinv_mul_delaySysMatrix_eq_one`, `delayPropagator`, `delay_propagation_unitary`, `delay_propagation_sum` |
| `MoriZwanzigCont.lean` | §2.2 (`eqn:ourMZ`), Appendix D (`eqn:contmls`) | `exists_complRows_rank_eq`, `moriZwanzigMatrix`, `moriZwanzig_memory_eq`, `moriZwanzig_eigenvalue_norm_eq_one`, `moriZwanzig_witness_nondecay_and_delay_exact`, `contTransitionMatrix`, `hasDerivAt_cont_delay_propagation` |
| `SlaterOrbitals.lean` | §3.1 Definitions 1–3 (`defn:spinorbitals`, `eqn:MO`, `eqn:spinorbital`, `eqn:slater`, `eqn:CIbasis`), Appendix B | `IsOrthonormalL2`, `IsSpinBasis`, `molecularOrbital`, `spinOrbital`, `spinOrbital_isOrthonormalL2`, `slaterDet`, `slaterDet_isOrthonormalL2`, `card_le_choose_of_pairwise_range_ne`, `ciBasisFn`, `ciBasisFn_isOrthonormalL2_iff_unitary` |
| `SuperoperatorSchur.lean` | §1.2 (`eqn:lvn0`), §3.2 (`eqn:superoperator`–`eqn:kronsum`), §4.3 (`eqn:sigreltol`), §4.5 & App. A.4 (`Schur`) | `vecCol`, `vecCol_mul_mul`, `superHamiltonian`, `fullDensityMatrix`, `exp_kronecker_sum`, `not_lvn_const_of_charpoly_ne`, `lvnObstructionWitnessQ`, `exists_complex_svd`, `truncatedSvdPinv`, `truncatedSvdPinv_isMoorePenroseInverse`, `rank_delaySysMatrix_one_eq_two_mul_sq_of_schur` |
| `HermitianBasis.lean` | §4.4 Definition 7 (`Hbasis`), Lemma 1 (`HermLem`), Propositions 3–5 (`Hermitian`, `traceconstr`, `identzero`), App. A.3 | `UpperTriPair`, `hermitianBasisElem`, `hermitianBasis`, `hermitianBasisMatrix`, `hermitian_linear_system_equiv`, `traceReducedMatrix`, `traceconstr_equiv`, `HermitianZeroPattern`, `zeroReducedMatrix`, `identzero_equiv`, `identzero_erratum_last_diag_zero_counterexample`, `identzero_erratum_single_offdiag_counterexample` |
| `ReducedDensity.lean` | §4.1 Definitions 4–6 (`def:fulldenop`–`eqn:Btendef`), §4.2 Proposition 1 (`Bten`), App. A.1 & App. B Theorem 1 (`constanttrace`) | `ciWavefn`, `fullDensityOp`, `marginalKernel`, `reducedDensityOp`, `bTensor`, `rdmOfP`, `bMatrix`, `rdmMatrix`, `rdmMatrix_eq_rdmOfP`, `bTensor_eq_sum_slater`, `bten_erratum_caseII_counterexample`, `bten_erratum_single_integral_counterexample`, `rdmOfP_trace_eq`, `rdmMatrix_trace_eq` |
| `TdciPropagation.lean` | §4.3 Proposition 2 (`Qprop`), §4.4 Proposition 6 (`Qpropsymm`), §5 (`eqn:RMSE`, `eqn:MAE`, `eqn:residual`), §6 (line 878), App. A.2–A.3 | `tdciHamiltonian`, `tdciStepPropagator`, `tdciCProd`, `tdciAProd`, `tdciDelayMatrix`, `qprop_exact`, `qprop_truncated_svd`, `qpropsymm_exact`, `qpropsymmAffineMap`, `qpropsymm_preserves_constraints`, `rdmRMSE`, `rdmMAE`, `linearResidual`, `tdciDelayOrbit`, `rdmRMSE_tdciDelayOrbit_eq_zero` |
| `OneElectronBase.lean` | Appendix C.1–C.2, C.4 (`eqn:fullham`, `eqn:H1t`, `eqn:coreSLresult`, `eqn:bplus`, `eqn:baction`, `eqn:slmatgen`, `eqn:newBBplus`) | `pairedDetIdx`, `pairedDetEmb`, `oneElectronH1`, `oneElectronFullHam`, `oneElectron_sto3g_coreSL`, `pairedScriptBTensor`, `pairedScriptBMatrix`, `pairedScriptBPinv`, `pairedBPinv_isMoorePenrose`, `pairedScriptBMatrix_mulVec_kronSum`, `pairedScriptBPinv_mulVec_kronSum`, `pairedScriptBPinv_mulVec_vecCol` |
| `OneElectron.lean` | Appendix C.1, C.3–C.4 (`eqn:appendixQLVN`, `eqn:memorylessprop`, `eqn:Qpropderived`, `eqn:Qallegedprop`) | `oneElectron_prop_C_cancellation`, `oneElectron_qprop_memoryless`, `oneElectron_qprop_memoryless_sto3g`, `oneElectron_qprop_memoryless_631g`, `oneElectron_hasDerivAt_rdmOfP_lvn`, `appC_sto3g_erratum_counterexample`, `appC_631g_erratum_counterexample` |
| `MolecularWitness.lean` | Joint non-vacuity witness instantiating §3–§5, Fig. 1–2, App. C on `EuclideanSpace ℝ (Fin 3)` | `hermiteOrbital3D`, `hermiteOrbital3D_isOrthonormalL2`, `witnessMOUnit`, `witnessCIUnit`, `witnessCI_isOrthonormalL2`, `witness_rdmMatrix_trace_eq`, `witnessZeroReducedMatrix_rank`, `molecular_witness_joint_qpropsymm`, `witness_rdm_spectral_obstruction`, `witness_oneElectron_memoryless` |

## Canonical Carrier Reuse

- **Vector spaces, norms, and matrix analysis**: `Mathlib` `Matrix`, `Matrix.PosDef`, `Matrix.IsHermitian`, `Matrix.unitaryGroup`, `Matrix.kroneckerMap`, `NormedSpace.exp`, `Submodule`, `AffineMap`; `TauCeti.Analysis.InnerProductSpace.SingularValues`, `TauCeti.Analysis.Matrix.{Frobenius,Normed,EuclideanLin}`, `TauCeti.LinearAlgebra.Matrix.Rank`, and `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` (`Matrix.pinv`, `Matrix.IsMoorePenroseInverse`) and `PaperLib.InformationTheory.QuantumEntropy.Gibbs` (`Matrix.IsDensityMatrix`).
- **$L^2$ measure spaces and Gaussian–Hermite orbitals**: `MeasureTheory.Measure.Prod`, `MeasureTheory.Measure.pi`, `MeasureTheory.MemLp`, `TauCeti.MeasureTheory.Function.Lp.Product`, `TauCeti.MeasureTheory.Constructions.Pi`, and `TauCeti.Analysis.SpecialFunctions.Hermite.Function.{Basic,Lp,Orthonormal}` on `EuclideanSpace ℝ (Fin 3)`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2403_15596
lake exe axioms --module Papers.arxiv_2403_15596
```
