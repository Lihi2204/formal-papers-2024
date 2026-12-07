# Relations between monotone complexity measures based on decision tree complexity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Farzan Byramji, Vatsal Jha, Chandrima Kayal, and Rajat Mittal,
*Relations between monotone complexity measures based on decision tree complexity*
(`arXiv:2406.07859`).

Every compiled definition, claim, lemma, proposition, theorem, and corollary in the paper is
formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms, inside `namespace Papers.arxiv_2406_07859`
reusing canonical Boolean-analysis and query-complexity carriers from `Mathlib`, `Cslib`, and
`CslibFrontier`.

## Source & Attribution

- **Title**: *Relations between monotone complexity measures based on decision tree complexity*
- **Author(s)**: Farzan Byramji, Vatsal Jha, Chandrima Kayal, Rajat Mittal
- **Copyright**: Copyright © 2024 Farzan Byramji, Vatsal Jha, Chandrima Kayal, Rajat Mittal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07859 (`arXiv:2406.07859`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [Papers/arxiv_2406_07859.lean](Papers/arxiv_2406_07859/) — Package root exporting all modules.
- [Defs.lean](Papers/arxiv_2406_07859/Defs.lean) — Support restriction `f_x`, monotone complexity measures (`ms`, `mbs`,
  `fmbs`, `MCC`), classical LP measures (`fbs`, `FC`), multilinear polynomial and Fourier sparsity,
  and block / iterated composition (`blockCompose`, `iterComp`).
- [Basic.lean](Papers/arxiv_2406_07859/Basic.lean) — Monotone complexity chains (`ms ≤ mbs ≤ fmbs ≤ MCC`), comparison with
  classical measures, all-zero agreement, negation identities, reindexing invariance, iterated
  composition associativity, and non-monotonicity characterizations.
- [OddMaxBit.lean](Papers/arxiv_2406_07859/OddMaxBit.lean) — Characterization of Boolean functions with `mbs(f) ≤ 1` via
  `ODD-MAX-BIT` up to coordinate permutation, bit negation, and dummy variables (Appendix B).
- [Composition.lean](Papers/arxiv_2406_07859/Composition.lean) — Tal's composition lower bound for `fbs`, monotone
  composition lower and upper bounds (`fmbs^0`, `mbs^z`, `fmbs^z`, `mbs(f ∘ g) ≤ fbs(f) · mbs(g)`),
  divergence of `mbs^z(f^l)`, and `MCC^z(f) ≤ mbs^z(f) · ms^{1-z}(f̃)` (Appendices A and B).
- [SymmetricMonotone.lean](Papers/arxiv_2406_07859/SymmetricMonotone.lean) — Equality
  `ms(f) = mbs(f) = fmbs(f) = MCC(f)` for monotone and symmetric Boolean functions
  (Theorem `thm:symm_monotone`), LP strong duality `fbs = FC`, greedy hitting-set bound
  `MCC(f) ≤ fmbs(f) · (log(spar f) + 1)`, and exact `OR_n` values.
- [SymmetricSparsity.lean](Papers/arxiv_2406_07859/SymmetricSparsity.lean) — Unconditional degree-reduction and KLMY bound
  `mbs(f) ≤ 8 · clog₂(2 · spar f)^2`, prime-degree sparsity lower bound for symmetric functions,
  and the asymptotic corollary `MCC(f) ≤ (1 + o(1)) log₂(spar f)` (Appendix D).
- [RatioLifting.lean](Papers/arxiv_2406_07859/RatioLifting.lean) — Infinite product bound
  `∏_{i=1}^∞ (1 - 2^{-i}) ≥ e^{-2}` (Proposition `ineq`) and the uniform ratio theorem
  `fmbs(f^l) ≤ p(n) · mbs(f^l)` (Theorem `thm: ratio`).
- [Lifting.lean](Papers/arxiv_2406_07859/Lifting.lean) — Submultiplicative measure lifting from `mbs` to `fmbs`
  (Corollary `lift_intro`), asymptotic corollaries for `MCC(f^l)` and `fmbs(f^l) ≤ mbs(f^l)^{1+c}`,
  and the `OR_2 ∘ AND_m` sparsity non-composition counterexample (Section 3.1 and Appendix B).
- [SparsityDegree.lean](Papers/arxiv_2406_07859/SparsityDegree.lean) — Fourier and polynomial sparsity-degree bounds
  `4^{deg(f)}` and `8^{deg(g)}`, XOR-shift lifting, and the equivalence
  `mbs(f) = O(log^α(spar f))` iff `s(f) = O(deg(f)^α)` (Theorem `s(f)-deg` and Appendix C).
- [Separations.lean](Papers/arxiv_2406_07859/Separations.lean) — Exponential sparsity vs. constant `MCC` (`AND_n ∘ OR_2`),
  explicit Gilmer–Saks–Srinivasan `Ω(bs^{3/2})` and `Ω(mbs^{3/2})` separations (Appendix E), and
  joint-hypothesis non-vacuity witnesses for `lift_intro` and `s(f)-deg`.

## Statement Coverage

All declarations live in `namespace Papers.arxiv_2406_07859` (reusing `Cslib.BooleanFunction`,
`Cslib.BitString.sensitivity`, `Cslib.QueryComplexity.blockSensitivity`,
`Cslib.QueryComplexity.certificateComplexity`, `Cslib.QueryComplexity.degree`,
`Cslib.threshold`, `Cslib.BitString.fourierCoeff`, and `Matrix.exists_mulVec_le_iff`).

| Paper item (`arxiv.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definitions 1–8 (`defi: s`, `bs`, `fbs`, `C`, `ms`, `mbs`, `fmbs`, `HSC`, L601–691) | `Cslib.BitString.sensitivity`, `Cslib.QueryComplexity.blockSensitivity`, `fractionalBlockSensitivity`, `Cslib.QueryComplexity.certificateComplexity`, `monotoneSensitivity`, `monotoneBlockSensitivity`, `fractionalMonotoneBlockSensitivity`, `monotoneCertificate` ([Defs.lean](Papers/arxiv_2406_07859/Defs.lean)) |
| Theorem `thm: ratio` (L514): `fmbs(f^l) / mbs(f^l) ≤ p(n)` | `ratioBound`, `fmbs_iterComp_le_ratioBound_mul_mbs_iterComp`, `fmbs_div_mbs_iterComp_le` ([RatioLifting.lean](Papers/arxiv_2406_07859/RatioLifting.lean)) |
| Corollary `lift_intro` (L523): lifting `mbs ≤ O(M^α)` to `fmbs` | `fmbsFor_false_le_rpow_of_submultiplicative`, `fmbs_le_rpow_two_mul_of_submultiplicative`, `fmbs_le_rpow_of_submultiplicative_not` ([Lifting.lean](Papers/arxiv_2406_07859/Lifting.lean)) |
| Section 3.1 counterexample (L533, L834): `OR_2 ∘ AND_m` | `sparsity_pow_degree_le_sparsity_blockCompose`, `orAndHalf`, `sparsity_orAndHalf`, `degree_orAndHalf`, `sparsity_iterComp_two_orAndHalf_ge` ([Lifting.lean](Papers/arxiv_2406_07859/Lifting.lean)) |
| Theorem `s(f)-deg` (L538, L1349) & converse | `sensitivity_le_const_mul_degree_rpow_of_mbs_le_log_sparsity_rpow`, `mbs_le_const_mul_clog_sparsity_rpow_of_sensitivity_le_degree_rpow` ([SparsityDegree.lean](Papers/arxiv_2406_07859/SparsityDegree.lean)) |
| Theorem `thm:symm_monotone` (L555, L1529): `ms = mbs = fmbs = MCC` | `monotoneSensitivity_eq_monotoneCertificate_of_isMonotoneBool`, `monotoneSensitivity_eq_monotoneCertificate_of_isSymmetric`, `monotone_measures_eq_of_isMonotoneBool_or_isSymmetric` ([SymmetricMonotone.lean](Papers/arxiv_2406_07859/SymmetricMonotone.lean)) |
| Lemma `tal's` (L921): `fbs(f ∘ g, z^{nm}) ≥ fbs(f, z^n) fbs(g, z^m)` | `fractionalBlockSensitivityAt_blockCompose_ge` ([Composition.lean](Papers/arxiv_2406_07859/Composition.lean)) |
| Lemma `fmbs composes` (L928): `fmbs^0(f ∘ g) ≥ fmbs^0(f) fmbs^0(g)` | `fractionalMonotoneBlockSensitivityFor_false_blockCompose_ge` ([Composition.lean](Papers/arxiv_2406_07859/Composition.lean)) |
| Lemma `mbs and fmbs of composition` (L948) | `monotoneBlockSensitivityFor_blockCompose_ge`, `fractionalMonotoneBlockSensitivityFor_blockCompose_ge` ([Composition.lean](Papers/arxiv_2406_07859/Composition.lean)) |
| Lemma `monotonicity under composition` (L955) | `monotoneBlockSensitivityFor_blockCompose_ge_max` ([Composition.lean](Papers/arxiv_2406_07859/Composition.lean)) |
| Corollary `lemma: fmbs monotone increasing` (L960) | `monotoneBlockSensitivityFor_iterComp_mono`, `two_pow_div_two_le_monotoneBlockSensitivityFor_iterComp`, `tendsto_monotoneBlockSensitivityFor_iterComp` ([Composition.lean](Papers/arxiv_2406_07859/Composition.lean)) |
| Theorem `HSC vs mbs and s` (L1094) | `monotoneCertificateFor_le_mul_monotoneSensitivityFor_comp_not` ([Composition.lean](Papers/arxiv_2406_07859/Composition.lean)) |
| Theorem `theo: mbs of composition` (L1111) | `monotoneBlockSensitivity_blockCompose_le` ([Composition.lean](Papers/arxiv_2406_07859/Composition.lean)) |
| Corollary `hsc vs mbslog` (L1241) | `monotoneCertificate_iterComp_le_ratioBound_mul_mbs_mul_log_sparsity_add_one`, `monotoneCertificate_iterComp_le_const_mul_mbs_mul_log_sparsity` ([Lifting.lean](Papers/arxiv_2406_07859/Lifting.lean)) |
| Corollary (Appendix B, L1257): `fmbs(f^l) ≤ mbs(f^l)^{1+c}` | `eventually_fmbs_iterComp_le_mbs_rpow` ([Lifting.lean](Papers/arxiv_2406_07859/Lifting.lean)) |
| Proposition `ineq` (L1276): `∏_{i=1}^∞ (1 - 2^{-i}) ≥ e^{-2}` | `prod_range_one_sub_two_pow_inv_ge_exp_neg_two`, `tprod_one_sub_two_pow_inv_ge_exp_neg_two` ([RatioLifting.lean](Papers/arxiv_2406_07859/RatioLifting.lean)) |
| Claim `mbs(f)=1` (L1314) & Lemma (L1322): `ODD-MAX-BIT` | `oddMaxBit`, `monotoneCertificate_eq_monotoneBlockSensitivity_of_le_one`, `exists_oddMaxBit_of_monotoneBlockSensitivity_le_one`, `two_le_monotoneBlockSensitivity_iterComp_two` ([OddMaxBit.lean](Papers/arxiv_2406_07859/OddMaxBit.lean)) |
| Claim (Appendix C, L1354) & Corollary `cor:spar-deg` (L1377) | `fourierSparsity_le_four_pow_degree`, `sparsity_le_two_pow_degree_mul_fourierSparsity`, `sparsity_le_eight_pow_degree` ([SparsityDegree.lean](Papers/arxiv_2406_07859/SparsityDegree.lean)) |
| Corollary (Appendix D, L1598): monotone `O(log^2 spar)` & symmetric `(1 + o(1)) log₂ spar` + `OR_n` tightness | `monotoneCertificate_le_const_mul_logb_sparsity_sq_of_isMonotoneBool`, `exists_monotoneCertificate_le_one_add_mul_logb_sparsity_of_isSymmetric`, `exists_monotoneCertificate_le_one_add_mul_logb_sparsity_of_large_sparsity` ([SymmetricSparsity.lean](Papers/arxiv_2406_07859/SymmetricSparsity.lean)); `sparsity_orFun`, `monotoneSensitivity_orFun`, `monotoneCertificate_orFun` ([SymmetricMonotone.lean](Papers/arxiv_2406_07859/SymmetricMonotone.lean)) |
| Appendix E examples (`AND_n ∘ OR_2`, XOR-shift lifting, Theorem `th: GSS` L1688, Lemma `lem: separation between fmbs and msb` L1694) | `andOrTwo`, `sparsity_andOrTwo`, `monotoneCertificate_andOrTwo_le`, `gssFun`, `gss_fbs_bs_separation`, `gss_fmbs_mbs_separation`, `exists_fmbs_ge_const_mul_mbs_rpow_three_halves` ([Separations.lean](Papers/arxiv_2406_07859/Separations.lean)); `shiftFun_monotone_lifting_summary` ([SparsityDegree.lean](Papers/arxiv_2406_07859/SparsityDegree.lean)) |
