# Spectral localization estimates for abstract linear Schrödinger equations (`arXiv:2409.10873v1`)

Lean 4 formalization of Jingxuan Zhang, *"Spectral localization estimates for abstract linear
Schrödinger equations"*, `arXiv:2409.10873v1` (compiled source: `MVENonLoc7.tex`, 2,174 lines,
`\end{document}` at line 2173).

All theorems and counterexamples in `Papers.arxiv_2409_10873` (exported via
`Papers/arxiv-2409.10873.lean`) are proved unconditionally in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Spectral localization estimates for abstract linear Schr\"odinger equations*
- **Author(s)**: Jingxuan Zhang
- **Copyright**: Copyright © 2024 Jingxuan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10873 (`arXiv:2409.10873v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every theorem and counterexample in `Papers/arxiv-2409.10873/` is proved unconditionally in Lean
under standard Lean axioms, with no custom axioms or unproved placeholders. Uncompiled `%`-commented
draft fragments in `MVENonLoc7.tex` (such as commented `corA.2`, `lemNfin'`, `rem:genphi`,
`corRempEst'`, and the commented appendix fragment `lemX`) are excluded.

### Scope and Generalizations

- **Section 1 norm localization `(locEst)`:** Taking expectation of the Heisenberg operator bound
  `(eLCgen)` when `C_V = 0` gives `‖P_{c|t|} ψ_t‖² ≤ C (‖P_0 ψ_0‖² + |t|⁻ⁿ ‖ψ_0‖²)`, yielding
  the `|t|^{-n/2}` norm remainder under commutator order `n + 1` (`locEst_half_order`) and the full
  `|t|^{-n}` remainder under doubled commutator order `2n + 1` (`locEst_of_double_order`).
- **Section 1 Strichartz tail estimate `(StrEst)`:** Under commutator order `n + 1`,
  `strichartzTailEst_sharp` proves `L^p_t(ℝ; L²_x)` integrability of `1_{X_{c|t|}^c} ψ_t` for all
  `p > 2 / n`; under doubled commutator order `2n + 1`, `strichartzTailEst_of_double_order` proves
  the full exponent range `p > 1 / n`.
- **Section 2.1, Remark 3 (`(eLCgen-)`):** `MVENonLoc7.tex` line 589 prints `P_0` inside
  `C(P_0 + C_V)|t|⁻¹` when substituting `φ ↦ -φ` into `(eLCgen)` (a missing `^-` superscript typo
  for the reflected projection `P_0^- = 1_{(-∞, 0)}(φ)`). `thmMain_neg` proves the exact reflected
  bound `α_t(P_{-c|t|}^-) ≤ P_0^- + C |t|⁻¹ (P_0^- + C_V) + C |t|⁻ⁿ`.
- **Section 2.1, Remark 4 (`eLCgenLow` and annular confinement):** `thmMain_lower` and
  `thmMain_lower_apply` generalize `0 < ϑ < θ` to all real `ϑ < θ`, and `thmMain_annular` holds for
  arbitrary real `a, b` (Remark 4 prints `a > b`, under which `(a, b)` is empty; the nontrivial
  regime is `a < b`).
- **Section 5.2, Lemma 5.4 (`inner_commutator_scaledOp_eq_hsExpansionRightOp`):** In
  `CommutatorContinuity.lean`, `inner_commutator_scaledOp_eq_hsExpansionRightOp` (and its ASTLO
  specialization `inner_commutator_astlo_eq_hsExpansionRightOp`) restricts `f` to bounded symbols
  (`∃ M, ∀ r, |f r| ≤ M`) rather than sublinear-growth symbols (`N(f, 1) < ∞`); all ASTLO cutoffs
  used in the paper (`IsAstloCutoff`) are bounded.
- **Section 4 nonlocal dispersive Hamiltonians:** `thmLocGen`, `corMVE`, and `corSoliton` are
  formalized for arbitrary densely defined self-adjoint Hamiltonians `H₀` satisfying `(C2)` and
  resolvent-domain invariance. Their concrete specializations `thmLocGen_nonlocal`, `corMVE_nonlocal`,
  `corSoliton_nonlocal`, and `corSoliton_radial` instantiate bounded self-adjoint nonlocal
  multiplication-plus-convolution operators `H₀ = M_W - T_K` on `L²` (`nonlocalPMap`) under `p = 0`
  and higher `1 ≤ p ≤ n + 1` Schur moment assumptions (including radial convolution kernels
  `K(x, y) = J(x - y)` such as the Japanese-bracket kernel `J(z) = (1 + ‖z‖²)^{-a/2}` with
  `a > d + n + 1`), alongside `locEstL2_sharp`, `tailEst_sharp`, and `strichartzTailEst_sharp` /
  `strichartzTailEst_of_double_order`. Singular or non-integrable kernels with `b ∈ [d, d + 1)`
  failing `p = 0` Schur integrability are excluded from `nonlocalPMap` (remaining covered by the
  abstract `thmLocGen`, `corMVE`, and `corSoliton` theorems once domain/self-adjointness/`(C2)` are
  supplied), and singular principal-value fractional Laplacians `(-Δ)^{1/2}` discussed in prose at
  lines 1543–1548 via Calderón's commutator theorem are literature background rather than
  formalized statements of this paper.
- **Joint intended-domain non-vacuity:** `nonlocal_japaneseBracket_intendedDomain_witness`
  simultaneously inhabits the hypotheses of `thmMain`, `locEstL2_sharp`, `tailEst_sharp`, and
  `strichartzTailEst_sharp` on a nonzero compactly supported `L²(ℝ^d)` state and radial
  Japanese-bracket Hamiltonian.

### Compiled-Source Statement Discrepancies & Sharp Repairs (`arXiv:2409.10873v1`)

1. **Differential recursive monotonicity estimates (`THMRME` / `thm:RME`) for `t ≤ 0`**
   (`MVENonLoc7.tex:734–740` Theorem 2.2, `MVENonLoc7.tex:939–949` Theorem 3.1,
   `arXiv:2409.10873v1`): Both theorems state the differential RME inequality for
   `A_s(t, χ) = χ((φ - c|t|)/s)` over all `t ∈ ℝ`, whereas for `t < 0` the adiabatic drift term in
   `∂_t A_s(t, χ)` flips sign and at `t = 0` differentiability fails when `χ'` is nonvanishing on
   spectral support. Disproved in `Papers.arxiv_2409_10873.erratum_THMRME_neg_time`,
   `Papers.arxiv_2409_10873.erratum_thmRME_neg_time`, and
   `Papers.arxiv_2409_10873.erratum_astlo_not_differentiable_at_zero`
   (`ErrataWitnessesRME.lean`). Repaired for `r > 0` and by time reversal `(-H₀, -V(-·))` for
   `t < 0` in `RecursiveMonotonicity.lean`, yielding the full `t ∈ ℝ` integrated bounds (`thmME`,
   `thmME_prime`, `thmME_prime_one`, `thmMain`).
2. **Missing resolvent-domain invariance `(z - φ)⁻¹ H₀.domain ⊆ H₀.domain`**
   (`MVENonLoc7.tex:542`, `MVENonLoc7.tex:1895–1935` Lemma 5.4, Eq. `(4.A.26)`,
   `arXiv:2409.10873v1`): Assuming only dense `A.domain ∩ φ.domain` and bounded form commutators
   does not prevent `(I - φ)⁻¹ u₀ ∉ A.domain`, violating Eq. `(4.A.26)` and bounded extension of
   `[A, (1 + φ²)⁻¹]`. Disproved in `Papers.arxiv_2409_10873.erratum_lemA2_counterexample`
   (`ErrataWitnessesAbstract.lean`, model in `ErrataRankOneOp.lean`). Repaired by explicitly
   requiring resolvent-domain invariance (`resolvent_inv_nonlocalPMap` discharges it for
   `nonlocalPMap`).
3. **Literal kernel commutator formula `(BpDef)` evaluates at `f(x)` instead of `f(y)`**
   (`MVENonLoc7.tex:1518` Eq. `(BpDef)`, `arXiv:2409.10873v1`): The printed formula
   `∫ K(x, y)(φ(x) - φ(y))^p f(x) dy` vanishes identically for radial convolution kernels and
   affine `φ(x) = x₀`, unlike Appendix A Eq. `(A.2)` (`MVENonLoc7.tex:2046`). Disproved in
   `Papers.arxiv_2409_10873.erratum_BpDef_vanishes_for_radial_kernel`
   (`ErrataWitnessesAnalytic.lean`); repaired in `NonlocalCommutators.lean` via the genuine kernel
   `mulCommKernel φ K p x y = (φ y - φ x)^p * K x y` acting on `f(y)`.
4. **Missing square root in Appendix A, Lemma A.1 (`lemA.1`, Eq. `(CommEst)`)**
   (`MVENonLoc7.tex:2030,2040` Lemma A.1, Eqs. `(A.1)` and `(CommEst)`,
   `arXiv:2409.10873v1`): With `M` defined as the product of row and column moment suprema, Schur's
   test yields `‖ad_f^k(A)‖ ≤ L^k √M`, whereas `(CommEst)` prints `L^k M` (which fails for
   `M < 1`). Disproved in `Papers.arxiv_2409_10873.erratum_lemA1_missing_sqrt`
   (`ErrataWitnessesAnalytic.lean`); repaired in `lemA1_lipschitz_schur` and
   `lemA1_radialConvolution` (`NonlocalCommutators.lean`).
5. **Missing monotonicity hypothesis `η' ≥ 0` in Proposition 3.4 (`propGeo`)**
   (`MVENonLoc7.tex:1350–1363` Proposition 3.4, `arXiv:2409.10873v1`):
   Without `η' ≥ 0`, a nonnegative bump supported inside `(0, δ)` can vanish on `[δ, ∞)`, violating
   Eq. `(chi-ts-est)`. Disproved in `Papers.arxiv_2409_10873.erratum_propGeo_missing_monotone`
   (`ErrataWitnessesRME.lean`); repaired by including `∀ x, 0 ≤ deriv η x` in `propGeo`
   (`Defs.lean`).
6. **Missing order bound `p ≤ ν` in Lemma 5.3 (`lemHSj-rep`)**
   (`MVENonLoc7.tex:1873` Lemma 5.3, `arXiv:2409.10873v1`): When `p > ν`,
   `z ↦ d\tilde{f}(z) (z - A)^{-(p+1)}` need not be integrable on `ℂ`. Disproved in
   `Papers.arxiv_2409_10873.erratum_lemHSj_rep_missing_p_le_nu`
   (`ErrataWitnessesAbstract.lean`); repaired in
   `PaperLib/Analysis/UnboundedOperator/HelfferSjostrand/Representation.lean` under `p ≤ ν`.
7. **Linear vs. quadratic `‖ψ₀‖_{L²}` right-hand side in Eqs. `(locEstL2)` and `(tailEst)`**
   (`MVENonLoc7.tex:475–490` Section 1 Eqs. `(locEstL2)` and `(tailEst)`, `arXiv:2409.10873v1`):
   Because `ψ_t` is linear in `ψ₀`, the left-hand side of `(locEstL2)` scales quadratically in
   `‖ψ₀‖_{L²}`, and summing `N` widely separated translates violates a linear bound in `(tailEst)`
   for unnormalized initial states. Disproved in `Papers.arxiv_2409_10873.erratum_locEstL2_not_linear`
   and `Papers.arxiv_2409_10873.erratum_tailEst_not_linear` (`ErrataWitnessesTail.lean`, model
   in `ErrataTailModel.lean`); repaired with the quadratic `C ‖ψ₀‖_{L²}²` bound in `locEstL2_sharp`
   and `tailEst_sharp` (`NonlocalApplications.lean`).

## Module & Section Mapping

| Source section / label (`MVENonLoc7.tex`) | Lean module | Main declarations |
| :--- | :--- | :--- |
| Sec. 2.2, 3.1, 3.3 (`Astchi`, `F`, `X1`, `X2`, `propGeo`) | `Defs.lean` | `spectralUpperProj`, `spectralLowerProj`, `scaledOp`, `astlo`, `IsAstloCutoff`, `stdAstloCutoff`, `IsAstloCutoff.const_mul`, `IsAstloCutoff.add_mul`, `propGeo` |
| Sec. 3.1, 5.2 (`lem5.5`, `AVcommEst`, HS bridge) | `CommutatorContinuity.lean` | `scaledOp_eq_scaledSpectralOp`, `astlo_eq_scaledSpectralOp`, `norm_commutator_astlo_le`, `continuous_hsExpansionRightOp_affineRescale`, `inner_commutator_astlo_eq_hsExpansionRightOp` |
| Sec. 3.1, Lemma 3.2 (`lem5.1`, Eq. `(4.4)`) | `CommutatorEstimate.lean` | `scaledOp_commutator_le_of_sym`, `scaledOp_commutator_le`, `astlo_commutator_le_of_sym`, `astlo_commutator_le` |
| Sec. 2.3.3, 2.3.4, 2.4, 3.2 (`THMME`, `THMME'`, `THMAP`, `MEMB`) | `MonotonicityEstimate.lean` | `IsDifferentialRMEFree`, `IsDifferentialRME`, `IsMonotonicityEstimate`, `thmME`, `thmME_prime`, `thmME_prime_one`, `thmME_interaction`, `thmME_prime_free`, `meState`, `thmAP_general_height`, `thmAP`, `manyBodyMonoEst` |
| Sec. 2.3.2, 3.1 (`THMRME`, `thm:RME`) | `RecursiveMonotonicity.lean` | `isDifferentialRMEFree_of_sym_commutators`, `isDifferentialRMEFree_of_commutators`, `isDifferentialRME_of_sym_commutators`, `isDifferentialRME_of_commutators`, `isDifferentialRMEFree_neg_of_commutators`, `isDifferentialRME_neg_of_commutators` |
| Sec. 1 `(locEst)`, Sec. 2.1 (`thmMain`, Rems. 1–3), Sec. 2.4 (`MEMB`) | `MainResults.lean` | `thmMain`, `thmMain_free`, `thmMain_commuting`, `thmMain_neg`, `thmMain_shift`, `locEst_half_order`, `locEst_of_double_order`, `manyBodyMonoEst_of_commutators` |
| Sec. 2.1 Remark 4 (`eLCgenLow`, annular confinement) | `MinimalEscapeVelocity.lean` | `thmAP_nonneg`, `thmMain_lower`, `thmMain_lower_apply`, `thmMain_annular` |
| Sec. 1, 4, App. A (`lemA.1`, `nonlocalPMap`, radial kernels) | `NonlocalCommutators.lean` | `spectralPVM_mulRealLp`, `exteriorSet`, `nonlocalOp`, `nonlocalPMap`, `isSelfAdjoint_nonlocalPMap`, `resolvent_inv_nonlocalPMap`, `lemA1_lipschitz_schur`, `lemA1_radialConvolution` |
| Sec. 1 `(locEstL2)`, `(StrEst)`, `(tailEst)`, Sec. 4.1 (`thmLocGen`, `corMVE`) | `NonlocalApplications.lean` | `thmLocGen`, `thmLocGen_nonlocal`, `corMVE`, `corMVE_nonlocal`, `locEstL2_sharp`, `tailEst_sharp`, `strichartzTailEst_sharp`, `strichartzTailEst_of_double_order` |
| Sec. 4 `(NLS)`, Sec. 4.1 (`corSoliton`, Fig. `fig:U`) | `NonlocalSoliton.lean` | `corSoliton`, `corSoliton_nonlocal`, `corSoliton_radial`, `nonlocal_japaneseBracket_intendedDomain_witness` |
| Discrepancy #2 helper model on `ℓ²(ℕ, ℂ)` | `ErrataRankOneOp.lean` | `rankOneDom0`, `rankOneOp`, `isSelfAdjoint_rankOneOp`, `hasBoundedFormCommutator_rankOneOp` |
| Discrepancies #1 & #5 counterexamples on `L²(ℝ)` | `ErrataWitnessesRME.lean` | `erratum_THMRME_neg_time`, `erratum_thmRME_neg_time`, `erratum_astlo_not_differentiable_at_zero`, `erratum_propGeo_missing_monotone` |
| Discrepancies #2 & #6 counterexamples (`ℓ²(ℕ)` & `L²(ℝ)`) | `ErrataWitnessesAbstract.lean` | `erratum_lemA2_counterexample`, `erratum_lemHSj_rep_missing_p_le_nu` |
| Discrepancies #3 & #4 counterexamples on `L²(ℝ)` | `ErrataWitnessesAnalytic.lean` | `erratum_BpDef_vanishes_for_radial_kernel`, `erratum_lemA1_missing_sqrt` |
| Discrepancy #7 box-kernel model & short-time escape mass | `ErrataTailModel.lean` | `coordIcc`, `coordLp`, `cutLp`, `boxJ`, `boxK`, `freePropagator_translateLp`, `tailWitness_lower_bound` |
| Discrepancy #7 counterexamples on `L²(ℝ)` | `ErrataWitnessesTail.lean` | `erratum_locEstL2_not_linear`, `erratum_tailEst_not_linear` |
