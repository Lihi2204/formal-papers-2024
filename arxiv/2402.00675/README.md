# A CRT Framework for Montgomery-Type Modular Reduction (`arXiv:2402.00675`)

Lean 4 (`v4.36.0`) formalization of Guangwu Xu, Yanze Yang, and Yiran Jia, *A CRT Framework for
Montgomery-Type Modular Reduction* (compiled manuscript title: *On Modular Algorithms and Butterfly
Operations in Number Theoretic Transform*, `arXiv:2402.00675`).

## Source & Attribution

- **Title**: *A CRT Framework for Montgomery-Type Modular Reduction*
- **Author(s)**: Guangwu Xu, Yanze Yang, Yiran Jia
- **Copyright**: Copyright © 2024 Guangwu Xu, Yanze Yang, Yiran Jia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.00675 (`arXiv:2402.00675`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization proves all mathematical definitions, propositions, algorithms, and counterexample
computations in Sections 2, 3, and 4 of `main.tex` unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms:

- **Section 2.1 (Fast Fourier Transform)**: Both radix-2 polynomial decompositions (Cooley–Tukey
  even/odd and Gentleman–Sande sum/difference) and recursive FFT algorithms (`Algorithm 2.1` and
  `Algorithm 2.2`), proved equivalent to `Cslib.dft` (`CslibFrontier.Foundations.Algebra.DFT`).
- **Sections 2.2 & 3 (CRT Treatment of Montgomery-Type Reduction)**: Qin's positive-use identity
  `p⁻¹ p + R⁻¹ R = 1 + p R` (`Proposition 3.1`), the unified CRT proofs of Classical Montgomery
  Reduction (`Algorithm 2.3` / `Proposition 3.2`, including a boundary-guard note and sharp repair)
  and Signed-Montgomery Reduction (`Algorithm 2.4` / `Proposition 3.3`), Plantard Reduction
  (`Algorithm 2.5`), the two's-complement arithmetic right-shift identity, and the CRT analysis
  and `Example 3.1` disproof of Signed Plantard Reduction (`Algorithm 2.6`) under both the signed
  floor `⌊·⌋_s` and the usual floor `⌊·⌋`.
- **Sections 2.3 & 4 (Modified Plantard Reduction & NTT Butterflies)**: Modified Plantard
  Reduction (`Algorithm 4.1` / `Proposition 4.1`), the improved forward NTT and backward INTT
  butterflies (`Algorithm 4.2` and `Algorithm 4.3`), the literature butterfly operations (NTL
  `Algorithm 2.7`, Harvey `Algorithm 2.8`, Scott `Algorithm 2.9`), Table 1 lattice-cryptography
  parameter validity (`Falcon`, `NewHope`, `CRYSTALS-KYBER`, etc.), and non-degenerate joint
  non-vacuity witnesses.
- **Section 4.3 (Empirical Benchmarks)**: Table 1 parameter validity is formally verified, while
  the C/GCC execution-time measurements in Table 2 are empirical hardware benchmarks outside the
  scope of formal proof.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2402_00675` and are re-exported through the
umbrella module `Papers/arxiv_2402_00675.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2402_00675/Basic.lean` | `modInv`, `signedMod` (and bridge to `ZMod.valMinAbs`), `signedFloor`, `twosComplementArithShift`, Proposition 3.1 (`qin_identity`), and CRT formulas (`eq:crt0`, `eq:crt`) |
| `Papers/arxiv_2402_00675/FFT.lean` | Polynomial splittings (`evenPart`, `oddPart`, `plusPart`, `minusPart`) and Algorithms 2.1–2.2 (`fft1`, `fft2`) bridged to `Cslib.dft` |
| `Papers/arxiv_2402_00675/MontgomeryCRT.lean` | Algorithms 2.3–2.6, Propositions 3.2–3.3, shared Plantard CRT engine (`plantard_crt_quotient_spec`), and Example 3.1 counterexamples |
| `Papers/arxiv_2402_00675/Butterfly.lean` | Algorithms 4.1–4.3, Proposition 4.1, Algorithms 2.7–2.9 (NTL, Harvey, Scott), Table 1 parameter validity, and joint non-vacuity witnesses |
| `Papers/arxiv_2402_00675.lean` | Public umbrella exporting all four submodules |

### Upstream Declarations Reused

- **`CslibFrontier.Foundations.Algebra.DFT`**: `Cslib.dft`, `Cslib.dft_coeff_eq_eval`,
  `Cslib.dft_eq_add_of_lt`, `Cslib.dft_eq_sub_of_le`
- **`CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal`**:
  `IsPrimitiveRoot.pow_two_pow_eq_neg_one`
- **`Mathlib`**: `ZMod.inv`, `ZMod.chineseRemainder`, `ZMod.valMinAbs`, `Real.goldenRatio`,
  `Polynomial`, `Int.ModEq`, `Nat.ModEq`, `Int.floor`, `Int.ceil`

## Main Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2402_00675` |
| :--- | :--- |
| Eq., `main.tex:200-213` | `evenPart`, `oddPart`, `eval_eq_evenPart_add_mul_oddPart` |
| Eq., `main.tex:215-226` | `plusPart`, `minusPart`, `eval_even_pow_eq_plusPart`, `eval_odd_pow_eq_minusPart` |
| Algorithm 2.1, `main.tex:229-250` | `fft1`, `fft1_eq_dft_of_pow_neg_one`, `fft1_correct` |
| Algorithm 2.2, `main.tex:252-270` | `fft2`, `fft2_eq_eval_of_pow_neg_one`, `fft2_correct`, `fft1_eq_fft2` |
| Algorithm 2.3, `main.tex:302-319` | `montgomeryRep`, `montgomeryParam`, `montgomeryRawStep`, `montgomeryRedcLiteral`, `montgomeryRedc` |
| Algorithm 2.4, `main.tex:338-353` | `signedMod`, `signedMontgomeryRedc` |
| Algorithm 2.5, `main.tex:362-378` | `plantardRedcRaw`, `plantardRedc`, `plantardRedc_correct` |
| Signed floor & two's-complement shift, `main.tex:388-427` | `signedFloor`, `signedFloor_eq_sign_mul_floor_abs`, `twosComplementArithShift_eq_floor` |
| Algorithm 2.6, `main.tex:402-415` | `signedPlantardRedcSignedFloor`, `signedPlantardRedcFloor` |
| Algorithm 2.7, `main.tex:448-473` | `ntlButterfly`, `ntlButterfly_correct` |
| Algorithm 2.8, `main.tex:484-505` | `harveyButterfly`, `harveyButterfly_correct` |
| Algorithm 2.9, `main.tex:514-534` | `scottButterfly`, `scottButterfly_correct` |
| Proposition 3.1, `main.tex:559-573` | `qin_identity`, `qin_identity_int`, `crt_scaled_identity`, `crt_two_moduli_modEq`, `crt_two_moduli_zmod` |
| Proposition 3.2, `main.tex:613-630` | `montgomeryRawStep_crt`, `montgomeryRedcLiteral_correct_weak`, `montgomeryRedcLiteral_counterexample`, `montgomeryRedc_correct`, `montgomeryRedc_pow_two_correct`, `montgomeryRedc_mul_montgomeryRep` |
| Proposition 3.3, `main.tex:634-678` | `signedMontgomery_dvd`, `signedMontgomery_eq_exact_div`, `seiler_correct` |
| Section 3.3 CRT analysis, `main.tex:680-734` | `signedPlantardExact`, `signedPlantardExact_crt_spec` |
| Example 3.1, `main.tex:742-764` | `signedPlantard_example_values`, `signedPlantard_counterexample_signedFloor`, `signedPlantard_counterexample_floor` |
| Algorithm 4.1 & Proposition 4.1, `main.tex:791-845` | `modifiedPlantardRedc`, `modifiedPlantard_correct`, `modifiedPlantard_correct_prescaled` |
| Algorithm 4.2, `main.tex:853-869` | `newNTTButterfly`, `newNTTButterfly_correct`, `newNTTButterfly_correct_prescaled` |
| Algorithm 4.3, `main.tex:878-894` | `newINTTButterfly`, `newINTTButterfly_correct`, `newINTTButterfly_correct_prescaled` |
| Table 1 parameter validity & witnesses, `main.tex:908-926` | `falcon_512_params_valid`, `falcon_1024_params_valid`, `kyber_256_params_valid`, `headline_theorems_nonvacuous` |

## Formalization Notes

1. **Boundary comparison in Algorithm 2.3 (`\label{alg-mont}`, `main.tex:312`, `arXiv:2402.00675`)**:
   In the pseudocode of Algorithm 2.3, the final conditional subtraction is written
   `if (t > p) then t := t - p` (formalized literally as `montgomeryRedcLiteral`). Under all
   standing and local hypotheses (odd `p > 1`, `R = 2^n > p`, `0 < T < p^2`), whenever `p ∣ T` we
   have `t = p`, so the strict guard leaves `t = p` unreduced rather than returning the canonical
   least nonnegative residue `0 ∈ [0, p)`.
   - `Papers.arxiv_2402_00675.montgomeryRedcLiteral_counterexample` exhibits the compiling
     counterexample `p = 3, R = 2^2 = 4, T = 3`, where all hypotheses hold and
     `montgomeryRedcLiteral 3 4 3 = 3`.
   - `Papers.arxiv_2402_00675.montgomeryRedcLiteral_correct_weak` verifies that the literal
     algorithm still satisfies the congruence `r ≡ T * R⁻¹ [MOD p]` and `0 < r ≤ p`.
   - `Papers.arxiv_2402_00675.montgomeryRedc` uses the standard non-strict guard `if t ≥ p`,
     and `montgomeryRedc_correct`, `montgomeryRedc_pow_two_correct`, and
     `montgomeryRedc_mul_montgomeryRep` prove canonical reduction into `[0, p)` and multiplicative
     closure of Montgomery representations.
2. **Pre-scaled twiddle factors in Algorithms 2.9, 4.2, and 4.3**:
   As is standard in Montgomery and Plantard NTT implementations, the raw modular multiplication
   steps in `alg-Scott`, `alg-newntt`, and `alg-newintt` scale by `β⁻¹` or `-2^(-2n)` modulo `p`.
   We prove both the direct modular congruences (`scottButterfly_correct`,
   `newNTTButterfly_correct`, `newINTTButterfly_correct`) and the pre-scaled twiddle-factor forms
   (`modifiedPlantard_correct_prescaled`, `newNTTButterfly_correct_prescaled`,
   `newINTTButterfly_correct_prescaled`) when the stored root of unity is pre-multiplied by
   `-2^(2n) mod p`.
3. **Explicit exponent and loop-depth bounds in Algorithms 4.1–4.3**:
   To avoid natural-number subtraction truncation in `2^(n - l - 2)`, we include `l + 2 ≤ n`
   alongside `p < 2^(n - l - 2)` (matching `2Np < β / 2` in `main.tex:788`). In `alg-newntt`,
   the half-range hypothesis `X, Y < 2^l * p / 2` requires `1 ≤ l` so that `2^(l - 1) * p` is an
   integer; in `alg-newintt`, the loop-depth bound `X, Y < 2^(layer - 1) * p` explained in
   `main.tex:896-898` is stated explicitly for `1 ≤ layer ≤ l` (specializing to `2^l * p / 2` at
   `layer = l`).
4. **Empirical experiments (Section 4.3, `main.tex:900-955`)**:
   The parameter sets in Table 1 (`Falcon`, `NewHope`, `R.EMBLEM`, `Hila5`, `CRYSTALS-KYBER`,
   `KCL`) are formally proved valid at word size `n = 32` (`falcon_512_params_valid`,
   `falcon_1024_params_valid`, `kyber_256_params_valid`). The runtime measurements in Table 2
   reflect empirical C/GCC timings and are not mathematical claims.
