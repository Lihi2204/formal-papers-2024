# Hiding Sensitive Information Using PDF Steganography (`arXiv:2405.00865`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryan Klemm and Bo Chen, *Hiding Sensitive Information Using PDF Steganography* (`arXiv:2405.00865`). All mathematical, algorithmic, probabilistic, geometric, analytical, and regular-language results from `main.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Hiding Sensitive Information Using PDF Steganography*
- **Author(s)**: Ryan Klemm, Bo Chen
- **Copyright**: Copyright © 2024 Ryan Klemm, Bo Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.00865 (`arXiv:2405.00865v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2405_00865` and are exported through [`Papers/arxiv_2405_00865.lean`](Papers/arxiv_2405_00865/):

- [`Defs.lean`](Papers/arxiv_2405_00865/Defs.lean): Core carriers (`DecimalOperand`, `EmbedParam`), decimal serialization (`formatDecimal`, `stripDecimalDigits`) interoperating with `Nat.toDecimal` and `Nat.ofDecimal?` (`CslibFrontier.Foundations.Data.Nat.ToDigits`), Step 4 decimal extension (`extendDigit`, `extendDigits`), LSB insertion and bitmask extraction over `Cslib.BitString n` (`lsbInsert`, `lsbMask`, `lsbExtractBits`, `lsbExtract`, `extractFromChars`), computable adaptive LSB embedding (`embedFuel`, `minExtSteps`, `embedOperand`), literal prefix-digit tracking variant (`embedOperandLiteralPrefix`), and heterogeneous multi-operand stream operations (`embedStream`, `extractStream`, `streamCapacityBits`).
- [`Algorithm.lean`](Papers/arxiv_2405_00865/Algorithm.lean): Value preservation under trailing-zero extension, exact decimal-string parsing round-trip, exact Step 4 byte-overhead formulas, sharp `2^n - 1` LSB perturbation bound, bitwise/modular equivalence, exact `1 / 2^n` zero-modification probability via `Cslib.Probability.PMF.uniformOfFintype` and `Cslib.BitString.uniformList`, guaranteed termination and minimal byte overhead, rational and real relative imperceptibility (`|v' - v| ≤ p * |v|`), end-to-end string and stream round-trip recovery, related-work comparisons (Wang et al. Methods 1–2 and Sofian et al.), concrete worked examples, and formalized source-algorithm edge cases.
- [`Operators.lean`](Papers/arxiv_2405_00865/Operators.lean): Complete 32-operator taxonomy (`PdfOperator`, `OperatorCategory`), cubic Bézier curve (`c`, `v`, `y`) relative perturbation stability, `3 × 3` homogeneous PDF affine transformation matrices (`cm`, `Tm`), rectangle subpath (`re`), PDF text-state equivalence (`TD ≡ -y TL; x y Td`), miter-limit (`M`) exact inversion, ISO 32000 benchmarks, derivative, strict anti-monotonicity, and asymptotic relative elasticity `→ 1`, regular-language operator detection (`numTokenRegex`, `operatorSeqRegex`) with regularity via `Cslib.Language.IsRegular.regex` and match invariance under embedding, and Section 5 case-study arithmetic verification.

## Mapping to the Source Paper

| Source section (`main.tex`) | Formalized result(s) (`Papers.arxiv_2405_00865.*`) |
| :--- | :--- |
| §3 Wang et al. Method 1 (`main.tex:112`) | `extendDigits_toRat`, `extendDigits_toReal`, `length_formatDecimal_extendDigits` |
| §3 Wang et al. Method 2 (`main.tex:112`) | `wang_method2_absError_lt` |
| §3 Sofian et al. `TJ` integer LSB (`main.tex:117`) | `sofian_integer_lsb_spec`, `example_sofian_98_to_99` |
| §4 Table 1 & Table 2 operator count (`main.tex:122-225`) | `PdfOperator`, `card_pdfOperator`, `card_pdfOperator_by_category`, `usable_operands_d0_d1` |
| §4 LSB `2^n - 1` max change (`main.tex:166-168`) | `lsbInsert_dist_le`, `abs_sub_lsbInsert_le`, `lsbInsert_dist_sharp`, `example_klemm_98_0_to_98_1` |
| §4 Step 1–5 Adaptive LSB algorithm (`main.tex:170-182`) | `embedOperand`, `ofDecimal?_stripDecimal_formatDecimal`, `withinTolerance_embedFuel`, `minExtSteps_spec`, `minExtSteps_upper_bound`, `embedOperand_relError_le`, `embedOperand_toReal_relError_le`, `witness_adaptive_extension_tf_12` |
| §4 Step 2 `1 / 2^n` no-change probability (`main.tex:175`) | `lsbInsert_eq_self_iff`, `embedOperand_eq_self_iff`, `prob_no_change_eq`, `prob_no_change_toReal`, `prob_no_change_embedOperand_eq`, `prob_no_change_uniformList` |
| §4 Step 4 byte overhead (`main.tex:179`) | `length_formatDecimal_extendDigit_of_scale_pos`, `length_formatDecimal_extendDigit_of_scale_zero`, `length_formatDecimal_extendDigits` |
| §4 Per-operator stream embedding (`main.tex:184`) | `embedStream`, `extractStream`, `extractStream_embedStream`, `embedStream_relError_le` |
| §4 Bit Extraction (`main.tex:227-233`) | `and_lsbMask_eq_mod`, `lsbInsert_eq_bitwise`, `testBit_lsbInsert`, `lsbExtractBits_lsbInsert`, `lsbExtract_embedOperand`, `extractFromChars_formatDecimal_embedOperand` |
| §4 Operator detection regexes (`main.tex:235-246`) | `numTokenRegex`, `operatorSeqRegex`, `numTokenRegex_isRegular`, `operatorSeqRegex_isRegular`, `formatDecimal_mem_numTokenRegex`, `embedOperand_formatDecimal_mem_numTokenRegex`, `formatOperatorInvocation_mem_operatorSeqRegex`, `formatOperatorInvocation_embedStream_mem_operatorSeqRegex` |
| §5 Case study calculations (`main.tex:299-327`) | `case_study_arithmetic_summary` |
| App. A `c`, `v`, `y` Bézier operators (`main.tex:414-459`) | `cubicBezier`, `bezierV`, `bezierY`, `cubicBezier_endpoints`, `cubicBezier_relPerturb_le`, `bezierV_relPerturb_le`, `bezierY_relPerturb_le` |
| App. A `re`, `cm`, `Tm`, `Td`, `TL`, `TD` (`main.tex:570-637, 1057-1304`) | `rectSubpath_closed`, `pdfAffineMatrix_id`, `pdfAffineMatrix_mul`, `applyPdfAffine_translate`, `applyPdfAffine_mul`, `execTD_eq_execTL_then_execTd` |
| App. A `M` miter limit analysis (`main.tex:702-734`) | `miterLimit_ge_one`, `miterAngle_mem_Ioc`, `miterAngle_miterLimit`, `miterLimit_miterAngle`, `miterLimit_benchmarks`, `miterAngle_strictAntiOn`, `hasDerivAt_miterAngle`, `miterAngle_elasticity_tendsto_one` |

## Formalization Notes

During formalization of `arXiv:2405.00865` (`main.tex`), we identified and resolved the following edge-case statement discrepancies in the prose description of the Section 4 embedding algorithm, each accompanied by a compiling theorem under standard Lean axioms:

1. **Zero-operand non-termination (`main.tex:177-179`)**: Steps 3–4 extend `O` by `O_ext = 10 * O` until `|O_S - O| ≤ p * O`. When `O = 0` (which appears in valid PDF operands such as `0 0.5 0.5 rg`, `0.5 0 0.5 0.5 k`, and `1000 0 d0`) and the embedded `n`-bit payload `s` is nonzero, `10^k * 0 = 0` for every `k`, so `|O_S - 0| = s > 0 = p * 0` holds at every iteration (`Papers.arxiv_2405_00865.zero_operand_never_terminates`). Termination and the relative-error bound hold unconditionally once the operand mantissa is positive (`0 < o.mantissa`, `0 < p`) in `minExtSteps_spec` and `embedOperand_relError_le`.
2. **Decimal-point placement under carry overflow (`main.tex:173, 181`)**: Step 1 specifies keeping track of the number of digits *before* the decimal point to restore the decimal point in Step 5. When LSB insertion carries across a power of `10`, the digit length of `O_S` increases by `1`, so placing the decimal point after the original integer-part digit count shifts the result down by a factor of `10`. For example, with `v = 9.9` (`⟨false, 99, 1⟩`), `n = 3`, `s = 111₂ = 7`, and `p = 5%`, Step 3 accepts `O_S = 103` (`|103 - 99| = 4 ≤ 4.95`), but restoring the decimal point after `1` leading digit yields `1.03` (relative error `887 / 990 > 89%`), violating the `5%` bound (`Papers.arxiv_2405_00865.step1_prefix_digit_tracking_fails`). Tracking the number of digits *after* the decimal point (`o.scale + k`) yields `10.3` (relative error `4 / 99 ≤ 5%`) and guarantees `|v' - v| ≤ p * |v|` for all positive mantissas (`embedOperand_relError_le`).
3. **Negative-operand sign guard (`main.tex:177`)**: Literal evaluation of `|O_S - O| ≤ p * O` for negative PDF operands (e.g., `-0.866` in `cm`/`Tm` or `-100` in `d1`) has no solution whenever `O < 0` and `p > 0`, since `p * O < 0 ≤ |O_S - O|` (`Papers.arxiv_2405_00865.negative_signed_tolerance_unsatisfiable`). Modeling operands with explicit sign and nonnegative mantissa `DecimalOperand` applies the tolerance check to `|O|` and guarantees `|v' - v| ≤ p * |v|` for signed operands uniformly.
4. **Minor editorial and rounding observations**:
   - Section 3 (`main.tex:115, 117`) refers to `31` operators, whereas Section 4 (`main.tex:122`), Table 1 (`main.tex:125-164`), Table 2 (`main.tex:186-225`), and Appendix A enumerate `32` usable operators (`32 + 41 = 73`, `card_pdfOperator`).
   - Step 4 (`main.tex:179`) notes that each extension adds `1` byte; this holds verbatim once a decimal point is present (`0 < o.scale`, `length_formatDecimal_extendDigit_of_scale_pos`), while the very first extension from an integer (`o.scale = 0`) inserts both `'.'` and `'0'`, adding `2` bytes (`length_formatDecimal_extendDigit_of_scale_zero`).
   - In Section 5 (`main.tex:319`), `335,872 / 1,444,290 ≈ 23.2552%` is reported as `23.25%` (truncated), whereas `418,039 / 22,491,828 ≈ 1.8586%` (`main.tex:325`) is reported as `1.86%` (rounded); `case_study_arithmetic_summary` verifies the exact rational intervals for all five ratios.
   - Empirical visual-inspection screenshots in Appendix A (`main.tex:463-1692`) and external Linux PDF stream compression tools (`pdftk`/`qpdf`, `main.tex:100-109`) are system/empirical components outside formal mathematical proof scope.
