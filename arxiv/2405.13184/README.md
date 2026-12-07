# Generalized Tribonacci Hyperbolic Spinors (`arXiv:2405.13184v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Generalized Tribonacci Hyperbolic Spinors* by Zehra İşbilir, Bahar Doğan Yazıcı, and Murat Tosun (`arXiv:2405.13184v1`), implemented strictly inside `namespace Papers.arxiv_2405_13184` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *Generalized Tribonacci Hyperbolic Spinors*
- **Author(s)**: Zehra İşbilir, Bahar Doğan Yazıcı, Murat Tosun
- **Copyright**: Copyright © 2024 Zehra İşbilir, Bahar Doğan Yazıcı, Murat Tosun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13184 (`arXiv:2405.13184v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Hyperbolic numbers $\mathbb{H}$ and split quaternions $\mathbb{H}_S$ are realized via `SplitComplex R := QuadraticAlgebra R 1 0` and `SplitQuaternion R := QuaternionAlgebra R (-1) 0 1`; third-order recurrences, generating functions, companion matrices, Binet formulas, Hessenberg determinants, and Cardano cubic roots reuse `Mathlib.Algebra.LinearRecurrence` and `PaperLib` modules (`PaperLib.Algebra.LinearRecurrence.{Basic,GeneratingFunction,Companion,KalmanBinet}`, `PaperLib.LinearAlgebra.Determinant.UpperHessenberg`, `PaperLib.Analysis.Real.CardanoCubic`).
- **Source discrepancies & sharp repairs**: Several local equations, indices, signs, and invertibility assumptions in `arXiv:2405.13184v1` contain typographical or hypothesis discrepancies (e.g., Theorems 3.4, 3.5 item 1, 3.6 items 3–4, 3.7, the $x^2$-coefficient of Theorem 3.8 / (3.4), `ζ₂` and exponent labels in Theorems 3.9–3.11, the non-vanishing vs. invertibility condition in Theorem 3.15, the `n ≥ 0` vs. `n ≥ 3` index slip in Theorems 3.1 and 4.1, and slips in Corollary 3.1). In each case, the formalization proves an explicit counterexample refuting the literal misprint over `ℝ` or `ℂ` together with the repaired theorem over general commutative rings or fields. See [Formalization Notes](#formalization-notes) for the full list.

## Module Overview

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2405_13184.lean](Papers/arxiv_2405_13184/) | Root module re-exporting all submodules of `Papers.arxiv_2405_13184` |
| [Defs.lean](Papers/arxiv_2405_13184/Defs.lean) | Section 2 hyperbolic spinor operators (`spinorConj`, `spinorCMat`, `spinorMate`, `spinorCartanConj`, `spinorSigma`), (2.1)–(2.7), spinor–split-quaternion isomorphism `splitQuatToSpinor`, `genTribRec`, `genTribSeq`, `genTribSplitQuat`, `genTribSpinor`, initial values (3.2), algebraic operations, and sharp recurrence `genTribSpinor_add_three` / `genTribSpinor_recurrence_ge_three` (Theorem 3.1) |
| [Conjugates.lean](Papers/arxiv_2405_13184/Conjugates.lean) | Conjugate spinors (`genTribSpinorStar`, `genTribSpinorBar`, `genTribSpinorTilde`, `genTribSpinorCheck`), spinor norm `genTribSpinorNorm` and split-quaternion reduced-norm agreement, Theorems 3.2–3.7 (with sharp repairs and 13 counterexamples), all 9 parameterized families (`gtnUsual`–`gtnRevThreePrimes`, Table 5), and all 38 concrete specializations (Table 3) |
| [Identities.lean](Papers/arxiv_2405_13184/Identities.lean) | Component recovery (2.6) (`two_mul_spinor_sq_eq`, `spinor_sq_eq_half_sigma`), restricted transform `genTribTransform` injectivity and non-surjectivity, companion matrix `genTribMatrix` power identity `genTribSpinor_matrix_pow` (Theorem 3.12, for all `n : ℕ`), and all 5 summation formulas of Theorem 3.13 (for all `m : ℕ`, in `CommRing` and `Field` forms) |
| [Generating.lean](Papers/arxiv_2405_13184/Generating.lean) | Formal `(SplitComplex R)⟦X⟧` generating function (Theorem 3.8 / (3.4): `denom_mul_genTribSpinorGF`, `genTribSpinorGF_eq_numerator_mul_inv`), real-analytic convergence and `HasSum`/`tsum` identities (`hasSum_genTribSpinor_re_mul_pow`, `hasSum_genTribSpinor_im_mul_pow`), and repair/counterexamples for the $x^2$ numerator display |
| [Binet.lean](Papers/arxiv_2405_13184/Binet.lean) | Characteristic cubic Vieta and Cardano factorizations, `genTribSeq_binet`, `binetZeta`, `genTribSpinor_binet` (Theorem 3.9), formal and `ℂ`-analytic `HasSum`/`tsum` exponential and Poisson generating functions (Theorems 3.10–3.11: `genTribSpinorEGF_eq`, `mk_tsum_genTribSpinor_egf`, `genTribSpinorPGF_eq`, `mk_tsum_genTribSpinor_pgf`), and counterexamples for `ζ₂` and repeated `e^{σ₁ y}` |
| [Determinants.lean](Papers/arxiv_2405_13184/Determinants.lean) | First `(n + 1) × (n + 1)` determinant (Theorem 3.14 / (3.8)) via `Matrix.linearRecurrenceHessenberg` (`det_genTribDet1Mat`); second determinant (Theorem 3.15 / (3.9)) under `IsUnit t` and `IsUnit (φ₀ k)` (`det_genTribDet2Mat_of_mul_eq_one`, `det_genTribDet2Mat`), witness `det_genTribDet2Mat_witness`, and zero-divisor counterexample `not_det_genTribDet2Mat_of_ne_zero` |
| [JacobsthalPadovan.lean](Papers/arxiv_2405_13184/JacobsthalPadovan.lean) | Corollary 3.1 (`(r, s, t, a, b, c) = (0, 1, 2, 1, 1, 1)`): initial values, recurrence, GF, explicit Cardano roots via `Real.cardanoRoot`, Binet, EGF, PGF, 3 sums, companion matrix power, both determinants, and 6 counterexamples to printing slips |
| [Polynomial.lean](Papers/arxiv_2405_13184/Polynomial.lean) | Section 4 generalized Tribonacci polynomial hyperbolic spinors over `R[X]`, evaluation homomorphisms at `x : R` (`eval_genTribPolySpinor`, `changeGenerator_mapRingHom_evalRingHom_genTribPolySpinor`), injectivity/non-surjectivity, and sharp polynomial recurrence (Theorem 4.1, `n ≥ 3`) |

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2405_13184
```

## Formalization Notes

All items below concern compiled statements and displays in `main.tex` (`arXiv:2405.13184v1`). In every case, the Lean formalization in `namespace Papers.arxiv_2405_13184` proves both the sharp repaired theorem (under standard Lean axioms) and, for false literal mathematical claims, a counterexample theorem over `ℝ` or `ℂ`.

1. **Conjugate linear-combination identities in Theorem 3.4 (`main.tex:865–889`)**
   - *Discrepancy*: All four displayed identities contain index, sign, or copy-paste discrepancies:
     - Item 1 (`main.tex:869–872`) writes `φ_n + φ̃_n = [-V_{n-1} + V_n j, V_n + V_{n-1} j]^t` instead of `[V_n - V_{n+2} + (V_{n+3} - V_{n+1}) j, -(V_{n+1} - V_{n+3}) + (V_{n+2} - V_n) j]^t`.
     - Item 2 (`main.tex:873–876`) writes `φ_n + φ̃_n` on the left-hand side of the identity for `φ_n - φ̃_n`.
     - Item 3 (`main.tex:879–882`) prints `[V_{n+3} + V_{n+5} j, ...]^t` in the first entry of `φ_n + φ̌_n` instead of `V_n + V_{n+1} + (V_{n+3} + V_{n+2}) j`.
     - Item 4 (`main.tex:883–887`) prints `[-V_{n+3} + V_{n+5} j]` in the second entry of `φ_n - φ̌_n` instead of `-(V_{n+1} + V_n) + (V_{n+2} + V_{n+3}) j`.
   - *Counterexamples & Repairs*: `Papers.arxiv_2405_13184.not_th_5_1_item1` through `not_th_5_1_item4` refute the literal formulas over `ℝ`; `genTribSpinor_add_tilde`, `genTribSpinor_sub_tilde`, `genTribSpinor_add_check`, and `genTribSpinor_sub_check` (`Conjugates.lean`) prove the sharp identities over any commutative ring `R`.

2. **Sign in Theorem 3.5, item 1 (`main.tex:895–898`)**
   - *Discrepancy*: The second component of `φ_n^* + φ̄_n` is printed as `2 V_{n+2} j`, whereas `φ_n^* + φ̄_n = [V_n - V_{n+3} j, V_{n+1} - V_{n+2} j]^t + [V_n - V_{n+3} j, -V_{n+1} - V_{n+2} j]^t` gives `-2 V_{n+2} j`.
   - *Counterexample & Repair*: `Papers.arxiv_2405_13184.not_th_6_item1` refutes the positive sign over `ℝ`; `genTribSpinorStar_add_bar` (`Conjugates.lean`) proves the sharp identity.

3. **Items 3–4 of Theorem 3.6 (`main.tex:924–932`)**
   - *Discrepancy*: Item 3 (`main.tex:924–927`) writes `φ_n^* + φ̌_n = [V_{n+3} + V_{n+5} j, V_{n+3} - V_{n+5} j]^t` instead of `[V_n + V_{n+1} + (-V_{n+3} + V_{n+2}) j, V_{n+1} + V_n - (V_{n+2} + V_{n+3}) j]^t`, and item 4 (`main.tex:929–932`) flips the sign of `(V_{n+3} - V_{n+2}) j` in the second component of `φ_n^* - φ̌_n`.
   - *Counterexamples & Repairs*: `Papers.arxiv_2405_13184.not_th_6_1_item3` and `not_th_6_1_item4` refute the literal statements over `ℝ`; `genTribSpinorStar_add_check` and `genTribSpinorStar_sub_check` (`Conjugates.lean`) prove the repaired identities.

4. **All six items of Theorem 3.7 (`main.tex:939–983`)**
   - *Discrepancy*: All six identities (`φ̄_n ± φ̃_n`, `φ̃_n ± φ̌_n`, `φ̄_n ∓ φ̌_n`) have index, sign, or copy-paste discrepancies relative to the conjugate definitions in `main.tex:786–809`.
   - *Counterexamples & Repairs*: `Papers.arxiv_2405_13184.not_th_8_1_item1` through `not_th_8_1_item6` refute the literal equations over `ℝ`; `genTribSpinorBar_add_tilde`, `genTribSpinorBar_sub_tilde`, `genTribSpinorTilde_add_check`, `genTribSpinorTilde_sub_check`, `genTribSpinorBar_sub_check`, and `genTribSpinorBar_add_check` (`Conjugates.lean`) prove the exact identities.

5. **Quadratic numerator coefficient in Theorem 3.8 (Generating Function, eq. (3.4)) (`main.tex:1019–1022`)**
   - *Discrepancy*: The auxiliary display for `φ₂ - r φ₁ - s φ₀` duplicates `φ₀ = [a + (r c + s b + t a) j, -b + c j]^t`, whereas expanding `φ₂ - r φ₁ - s φ₀` yields `[c - r b - s a + t c j, -t a + t b j]^t`.
   - *Counterexamples & Repairs*: `Papers.arxiv_2405_13184.not_genTribSpinor_gf_second_coeff_eq_zero_term` and `not_genTribSpinor_gf_second_coeff_eq_explicit_zero` (`Generating.lean`) refute the duplicate display over `ℝ`; `genTribSpinor_gf_coeff_two`, `denom_mul_genTribSpinorGF`, `genTribSpinorGF_eq_numerator_mul_inv`, and `hasSum_genTribSpinor_{re,im}_mul_pow` formalize the exact generating function.

6. **Binet formula `ζ₂` in Theorem 3.9 and exponent indices in Theorems 3.10–3.11 (eq. (3.7) / PGF) (`main.tex:1064, 1083, 1111, 1122, 1132`)**
   - *Discrepancy*:
     - In the Binet formula (Theorem 3.9, `main.tex:1064`), `ζ₂` is printed with the complex unit `i` (`(-1 + σ₂ i) σ₂`) instead of the hyperbolic unit `j` (`(-1 + σ₂ j) σ₂`). In addition, the intermediate proof display (`main.tex:1083`) omits a minus sign and writes `σ₁^{n+1}` in the second denominator-paired term.
     - In Theorem 3.10 (eq. (3.7), `main.tex:1111, 1122`) and Theorem 3.11 (Poisson generating function, `main.tex:1132`), all three numerator terms print `e^{σ₁ y}` instead of `e^{σ₁ y}`, `e^{σ₂ y}`, and `e^{σ₃ y}`.
   - *Counterexamples & Repairs*: `Papers.arxiv_2405_13184.not_genTribSpinor_binet_literal_zeta2_I`, `not_genTribSpinor_egf_literal_sigma1`, and `not_genTribSpinor_pgf_literal_sigma1` (`Binet.lean`) refute the literal statements over `ℂ`; `binetZeta`, `genTribSpinor_binet`, `genTribSpinorEGF_eq`, `mk_tsum_genTribSpinor_egf`, `genTribSpinorPGF_eq`, and `mk_tsum_genTribSpinor_pgf` prove the repaired identities.

7. **Invertibility condition in Theorem 3.15 (`main.tex:1234–1250`)**
   - *Discrepancy*: Entry `(2, 3)` of eq. (3.9) requires `1 / φ₀` in the hyperbolic ring `SplitComplex R` and entries below row `3` require `1 / t`, under the stated side condition *"where denominators are not zero"* (`main.tex:1249`). Because `SplitComplex ℝ` has nonzero zero-divisors along the null lines (`x² - y² = 0`), `φ₀ k ≠ 0` is insufficient for `φ₀ k` to be invertible.
   - *Counterexample & Repair*: `Papers.arxiv_2405_13184.not_det_genTribDet2Mat_of_ne_zero` (`Determinants.lean`) proves that at `(r, s, t, a, b, c) = (0, 1, 2, 1, 2, 2)`, `n = 2`, `k = 1`, we have `t = 2 ≠ 0` and `φ₀ 1 = -2 + 2j ≠ 0`, yet `¬ IsUnit (φ₀ 1)` and no `φ0Inv : SplitComplex ℝ` makes the determinant equal `φ₂ 1`. `det_genTribDet2Mat_of_mul_eq_one`, `det_genTribDet2Mat`, and `det_genTribDet2Mat_witness` establish the sharp unit/inverse form.

8. **Printing discrepancies in Corollary 3.1 (`main.tex:1277–1388`)**
   - *Discrepancies*:
     - Bullet 2 (`main.tex:1301, 1303`): the middle fraction prints denominator `1 - x^2 - x^3` instead of `1 - x^2 - 2x^3`, and the right-hand second component prints `-1 - x - 2x^2 + (1 + 3x) j` instead of `-1 - x - 2x^2 + (1 + 3x + 2x^2) j`.
     - Bullet 3 (`main.tex:1317`): labels the third characteristic root `\varrho_3` instead of `\sigma_3`.
     - Bullets 4–5 (`main.tex:1324, 1330`): the third term of the EGF and PGF prints `(\sigma_3 + 1) \sigma_2` instead of `(\sigma_3 + 1) \sigma_3`.
     - Bullet 8 (`main.tex:1376, 1381`): the second determinant includes `1 / ῠ₀`, which fails to exist on component `k = 1` where `ῠ₀ 1 = -1 + j` is a zero-divisor (`k = 0` has `ῠ₀ 0 = 1 + 3j` with inverse `-1/8 + 3/8 j`), and entry `(n - 1, n)` at `main.tex:1381` prints `1` instead of `t = 2`.
   - *Counterexamples & Repairs*: `Papers.arxiv_2405_13184.not_cor1_gf_denom`, `not_cor1_gf_second_comp`, `not_cor1_egf_literal_sigma2`, `not_cor1_pgf_literal_sigma2`, `not_isUnit_jacPadSpinor_zero_one`, and `not_cor1_det2_literal_entry_one` (`JacobsthalPadovan.lean`) formalize the counterexamples; the sharp repairs (`denom_mul_jacPadSpinorGF`, `jacPadSpinorGF_eq_numerator_mul_inv`, `jacPadSpinor_binet`, `mk_tsum_jacPadSpinor_egf`, `mk_tsum_jacPadSpinor_pgf`, `det_jacPadDet2Mat_real`) are proved in the same module.

9. **Index range in Theorems 3.1 and 4.1 (`main.tex:644, 1407`) and minor typographical notes in definitions, tables, and prose**
   - *Index & typographical slips*:
     - Theorems 3.1 (`main.tex:644`) and 4.1 (`main.tex:1407`) state the third-order recurrence `φ_n = r φ_{n-1} + s φ_{n-2} + t φ_{n-3}` *"for all n ≥ 0"* rather than `n ≥ 3` (consistent with eq. (1.3)); the formalization proves both the shifted `n + 3` (`∀ n : ℕ`) and `3 ≤ n` forms.
     - Section 2.1 (`main.tex:231, 236`) prints sign slips in the split-quaternion multiplication display (`-q₁ p₀`, `-q₁ p₂`, and `-q₀ p₀` inside `g`), and Section 2.3 (`main.tex:341, 344`) writes `q ∈ ℝ` / `f : ℍ → 𝕊` for `q ∈ ℍ_S` / `f : ℍ_S → 𝕊`.
     - Table 2 (`main.tex:450, 454`) and Table 5 (`main.tex:756, 759–762`) repeat `n - 1` instead of `n - 2` in rows 8–9 of the scalar table, print `2 φ_{n-1}` instead of `2 ϕ_{n-1}` in row 8 of the spinor table, and print `τ_n` instead of `ν_n` in row 9 of the spinor table.
     - Section 3 prints `V_{n+3} j` for `V_{m+3} j` (`main.tex:626`), `V_{n+1} i` for `V_{n+1} j` (`main.tex:656`), and *"Padovan hyperbolic spinor"* in the caption of Table 4 (`main.tex:677`).
   - *Formalization*: `splitQuatToSpinor` (`Defs.lean`), `genTribSpinor_add_three` / `genTribSpinor_recurrence_ge_three` (`Defs.lean`), `genTribPolySpinor_add_three` / `genTribPolySpinor_recurrence_ge_three` (`Polynomial.lean`), and Tables 5 and 3 (`Conjugates.lean`) formalize the clean mathematical definitions, recurrences (`n ≥ 3`), and specializations directly.
