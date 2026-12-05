# On the use of dynamical systems in cryptography (`arXiv:2405.03038`)

Lean 4 (`v4.36.0`) formalization of Samuel Everett, *On the use of dynamical systems in cryptography* (`arXiv:2405.03038`).

## Overview & Scope

This package formalizes the cryptographic definitions and foundational reductions of Section 2, the dynamical-systems framework and tent-map analysis of Section 3, and the parallel argmin candidate one-way function and open problem of Section 4, proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All sound definitions and theorems of Sections 2, 3.2, and 4 are proved without `sorry` or extra axioms, including an executable polynomial-time discretized tent-map generator, a polynomial-time interval-shrinking inverter refuting `Cslib.Crypto.OneWay`, and polynomial-time distinguishers unconditionally refuting `Cslib.Crypto.PseudorandomGenerator`. Four general claims in Section 3.1 (Algorithm Steps 1–3 and Remarks 2–3) are false under the paper's own standing hypotheses and are formally refuted on the full tent map `f(x) = 2 min(x, 1 - x)` with explicit finite-piece step encoders; accordingly, the general-case correctness and polynomial-time guarantee of the Section 3.1 algorithm that depends on those claims is omitted (see [Refuted Claims in Section 3](#refuted-claims-in-section-3) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *On the use of dynamical systems in cryptography*
- **Author(s)**: Samuel Everett
- **Copyright**: Copyright © 2024 Samuel Everett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.03038 (`arXiv:2405.03038`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2405_03038` | Root export | Re-exports all five submodules. |
| `Papers.arxiv_2405_03038.CryptoDefs` | Section 2 (`main.tex:164-258`) | Definitions 2.1–2.4 (poly-time, PPT, negligible functions, PRGs, OWFs/OWPs), Yao's next-bit bounds, PRG XOR stream encryption security, and OWF/OWP-to-PRG implications via `Cslib` and `CslibFrontier`. |
| `Papers.arxiv_2405_03038.DynamicsDefs` | Section 3 (`main.tex:259-349`) | Unit interval `unitIcc`, dyadic grids `dyadicGrid`, unimodality, Devaney chaos, finite-piece step functions, stream outputs, candidate sets `candidateSet`, tent map `tentMap`, threshold encoder `tentEncoder`, and integer dyadic step `dyadicTentStep`. |
| `Papers.arxiv_2405_03038.GeneralAttack` | Section 3.1 & Remarks 5, 7 (`main.tex:270-324, 352-354, 386-389`) | Unconditional proofs of unimodality and full Devaney chaos for `tentMap 2`, surjectivity characterization (Remark 7), joint standing-hypothesis witness, pigeonhole lower bounds (Remark 5), and formal refutations of the four false general Section 3.1 claims. |
| `Papers.arxiv_2405_03038.TentMapAttack` | Section 3.2 (`main.tex:325-390`) | Exact 4-step worked example (`C = [0, 1, 0, 0]`), general interval-halving theorem (`1/2^t`), dyadic recovery up to `y ↔ 1 - y` (Remark 6 repair + strict-uniqueness refutation), exact dyadic collapse and line-380 preimage-parity refutation, executable poly-time `tentWordGenerator`, poly-time inverter `tentWordInvert`, and formal OWF / PRG / indistinguishability breaks. |
| `Papers.arxiv_2405_03038.HardProblem` | Section 4 (`main.tex:392-438`) | Parallel argmin map `parallelMinIndex` (Eqs. (7)–(8)), candidate map `parallelMinCandidate`, Problem 1 & Open Question 1 (`Question1`), OWF and HILL PRG consequences under `¬ Question1`, non-vacuity / necessity-of-chaos witness `question1_id`, and exact dyadic collapse analysis for `tentMap 2`. |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2405_03038.*`) | Status |
| :--- | :--- | :--- |
| Definition 2.1 (`main.tex:189-193`) | `IsPolyTime`, `IsPPTAlgorithm` | Formalized |
| Definition 2.2 (`main.tex:197-199`) | `IsNegligible`, `isNegligible_iff_inv_poly` | Formalized |
| Definition 2.3 (, `main.tex:208-219`) | `IsPRG`, `isPRG_indistinguishable`, `isPRG_expansion_polyBounded` | Formalized |
| Yao's next-bit characterization (`main.tex:220`) | `yao_distinguisher_le_sum_nextBit`, `yao_nextBit_to_distinguisher` | Formalized |
| PRG XOR stream encryption (`main.tex:222`) | `prgXorEncrypt`, `prgXorEncrypt_involutive`, `prgXorEncrypt_indistinguishable` | Formalized |
| Definition 2.4 (, `main.tex:230-240`) | `IsOWF`, `IsOWP` | Formalized |
| OWP / OWF implies PRG (`main.tex:244`) | `exists_prg_of_owp`, `exists_prg_of_owf` | Formalized |
| Standing Section 3.1 model (`main.tex:272-287`) | `unitIcc`, `dyadicGrid`, `IsUnimodalOnIcc`, `IsDevaneyChaoticOnIcc`, `IsStepFunctionOnIcc`, `candidateSet`, `standing_hypotheses_nonvacuous` | Formalized |
| Section 3.1 Algorithm Step 1 (`main.tex:295`) | `refute_step1_even_root_count` | Refuted |
| Section 3.1 Algorithm Step 2 & Remark 3 (, `main.tex:297, 317-319`) | `refute_remark3_strict_shrinking` | Refuted |
| Section 3.1 Remark 2 (`main.tex:313-315`) | `refute_remark2_interval_count` | Refuted |
| Section 3.1 Algorithm Step 3 Eq. (4) (`main.tex:301-304`) | `refute_step3_poly_dyadic_candidates` | Refuted |
| Tent map & threshold encoder (`main.tex:334-348`) | `tentMap`, `tentEncoder`, `tentStreamBit`, `tentMap_two_isUnimodalOnIcc`, `tentMap_two_isDevaneyChaoticOnIcc` | Formalized |
| Remark 5 (`main.tex:352-354`) | `short_prefix_not_injective_bitString`, `short_prefix_not_injective_dyadicGrid` | Formalized |
| Section 3.2 worked example Steps 1–4 (`main.tex:356-364`) | `tent_example_step1`, `tent_example_step2`, `tent_example_step3`, `tent_example_step4` | Formalized (exact intervals) |
| Section 3.2 interval halving & Remark 6 (`main.tex:366-368`) | `tent_candidateSet_subset_two_intervals`, `tent_dyadic_unique_up_to_symmetry`, `refute_remark6_strict_uniqueness` | Repaired + strict uniqueness refuted |
| Section 3.2 dyadic arithmetic (`main.tex:380`) | `tentMap_two_mapsTo_dyadicGrid`, `dyadicTentStep_even`, `tentMap_two_dyadic_collapse`, `refute_line380_preimage_opposite_parity` | Exact dynamics formalized + parity claim refuted |
| Section 3.2 polynomial-time attack & PRG/OWF break (`main.tex:305, 340-368`) | `tentWordGenerator`, `computableInPolyTime_tentWordGenerator`, `tentWordInvert`, `tentWordGenerator_tentWordInvert`, `computableInPolyTime_tentWordInvert`, `not_oneWay_tentWordGenerator`, `not_pseudorandomGenerator_tentWordGenerator`, `not_computationallyIndistinguishable_tentWordGenerator`, `advantage_tentAttackDistinguisher_ge` | Formalized |
| Remark 7 (`main.tex:386-389`) | `tentMap_surjOn_unitIcc_iff` | Formalized |
| Section 4 Eqs. (7)–(8) (`main.tex:400-417`) | `parallelMinIndex`, `parallelMinIndex_isMin`, `parallelMinIndex_le_of_isMin`, `parallelMinIndex_eq_of_strictMin`, `parallelMinIndex_conj_strictMono` | Formalized |
| Problem 1 & Open Question 1 (, , `main.tex:420-430`) | `parallelMinOutput`, `parallelMinCandidate`, `parallelMinCandidate_stretches`, `Question1`, `oneWay_of_not_question1`, `exists_prg_of_not_question1`, `question1_id` | Formalized |
| Exact dyadic `tentMap 2` behavior in Problem 1 | `tentMap_two_parallelMinIndex_collapse`, `tentMap_two_parallelMinOutput_tail_false`, `tentMap_two_parallelMinOutput_not_injective` | Formalized |

## Refuted Claims in Section 3

All refutations below satisfy the paper's standing Section 3.1 hypotheses — jointly inhabited via `Papers.arxiv_2405_03038.standing_hypotheses_nonvacuous` (`IsUnimodalOnIcc (tentMap 2)`, `IsDevaneyChaoticOnIcc (tentMap 2)`, `SurjOn (tentMap 2) unitIcc unitIcc`, and `IsStepFunctionOnIcc`) — and are proved under standard Lean axioms (`arXiv:2405.03038`).

- **Section 3.1 Algorithm Step 1 (`main.tex:295`, `arXiv:2405.03038`)**: even root-count claim, refuted by `Papers.arxiv_2405_03038.refute_step1_even_root_count` (`tentMap 2` attains peak `1` at the unique root `1/2`, odd count `1`, and the combined endpoint set `{1/2, 1}` for `tentEncoder` has `3` roots `{1/4, 1/2, 3/4}`, odd).
- **Section 3.1 Remark 3 (`main.tex:317`, `arXiv:2405.03038`) and Algorithm Step 2 (`main.tex:297`)**: strict shrinking and uniform contraction claim, refuted by `Papers.arxiv_2405_03038.refute_remark3_strict_shrinking` (`thresholdStep (3/4)` on realized `[true, false]` from `1/2 ∈ dyadicGrid n` yields `A^(2) = A^(1) = (3/8, 5/8)` with no strict shrinking and no contraction factor `C < 1`).
- **Section 3.1 Remark 2 (`main.tex:313`, `arXiv:2405.03038`)**: `|E_i| ≤ 2s` and polynomial interval-count bound, refuted by `Papers.arxiv_2405_03038.refute_remark2_interval_count` (`bandEncoder` with `s = 3` pieces requires `≥ Nat.fib (n + 1)` intervals for `0^n`, exceeding `2s = 6` at `n = 5` and eventually exceeding every polynomial `C (n + 1)^d`).
- **Section 3.1 Algorithm Step 3, Eq. (4) (`main.tex:303`, `arXiv:2405.03038`)**: polynomial dyadic-candidate bound, refuted by `Papers.arxiv_2405_03038.refute_step3_poly_dyadic_candidates` (`bandEncoder` leaves `≥ Nat.fib (n + 1)` dyadic candidates in `A^(t) ∩ dyadicGrid n` for `0^t` for every `n ≥ 1` and every `t : ℕ`, exceeding every polynomial `C (n + 1)^d`).
- **Section 3.2 Remark 6 (`main.tex:367`, `arXiv:2405.03038`)**: strict uniqueness of `y`, refuted by `Papers.arxiv_2405_03038.refute_remark6_strict_uniqueness` (`1/4` and `3/4` produce identical infinite streams by `f(1 - x) = f(x)`; sharply repaired up to `y ↔ 1 - y` by `Papers.arxiv_2405_03038.tent_dyadic_unique_up_to_symmetry`).
- **Section 3.2 dyadic preimage parity claim (`main.tex:380`, `arXiv:2405.03038`)**: refuted by `Papers.arxiv_2405_03038.refute_line380_preimage_opposite_parity` (preimage numerators `r` and `2^l - r` of even `2r ≤ 2^l` always have the same parity, odd numerators have `0` preimages in `dyadicGrid l`, and `1` has unique preimage `1/2`).

Downstream results not formalized (depend on refuted Section 3.1 Algorithm Step 1, Algorithm Step 2 / Remark 3, Remark 2, and Algorithm Step 3 Eq. (4)): the general-case correctness and polynomial-time security-break claim for the Section 3.1 Algorithm (`main.tex:289-308`) over arbitrary continuous unimodal Devaney-chaotic maps `f` and arbitrary polynomial-time step functions `g`. The concrete Section 3.2 tent-map attack (`μ = 2`, `tentEncoder`) does not depend on those general claims and is proved unconditionally in `TentMapAttack.lean`.

## Formalization Notes

- **Section 3.1 general interval-shrinking claims (`main.tex:295-319`, `arXiv:2405.03038`)**: As formalized in `GeneralAttack.lean` (`refute_step1_even_root_count`, `refute_remark3_strict_shrinking`, `refute_remark2_interval_count`, `refute_step3_poly_dyadic_candidates`), the four general claims stated in Steps 1–3 and Remarks 2–3 do not hold for arbitrary unimodal Devaney-chaotic interval maps and finite-piece step functions. The root-count parity issue occurs whenever an endpoint attains the critical value; non-shrinking occurs when `f(A^(i))` lies inside a single constancy interval of `g`; and exponential interval splitting (`≥ Fib(n + 1)`) and exponential dyadic survivorship occur when `g` avoids a subshift-of-finite-type forbidden band. In Section 3.2 (`TentMapAttack.lean`), by contrast, the symmetric `μ = 2` tent map with the midpoint threshold `g(x) = 1_{x > 1/2}` enjoys exact branch inversion (`tentBranchInv`), yielding exact factor-`1/2` interval halving and an unconditional polynomial-time break of both `OneWay` and `PseudorandomGenerator`.
- **Section 3.2 worked example endpoint conventions (`main.tex:358-362`, `arXiv:2405.03038`)**:
  - At Step 2 (`main.tex:359`), the text writes open intervals `(0.125, 0.25)` and `(0.75, 0.875)`. Under the exact definition `g(x) = 1` iff `1/2 < x` (`main.tex:342-346`), `f^2(1/4) = f^2(3/4) = 1 > 1/2`, so the exact candidate set is the half-open union `(1/8, 1/4] ∪ [3/4, 7/8)` (`tent_example_step2`), which at Step 3 (`main.tex:361`) narrows to `[3/16, 1/4] ∪ [3/4, 13/16]` (`tent_example_step3`).
  - At Step 4 (`main.tex:362`), the text displays four-decimal rounded endpoints `(0.2188, 0.25)` and `(0.75, 0.7813)`. The exact dyadic intervals are `[7/32, 1/4] ∪ [3/4, 25/32]`, where `7/32 = 0.21875` and `25/32 = 0.78125` (`tent_example_step4`).
- **Section 3.2 Remark 6 symmetry (`main.tex:367`, `arXiv:2405.03038`)**: Because `f(1 - x) = f(x)` for the tent map, observing `n` bits determines a dyadic key in `I_n` uniquely up to reflection `x ↔ 1 - x` (`tent_dyadic_unique_up_to_symmetry`), rather than strictly uniquely (`refute_remark6_strict_uniqueness`). Either representative generates the exact same future bit stream from step `1` onward (`tentWordGenerator_tentWordInvert`).
- **Section 3.2 exact dyadic collapse (`main.tex:380`, `arXiv:2405.03038`)**: Under exact dyadic arithmetic on `I_l`, `f(k/2^l) = (2 min(k, 2^l - k))/2^l` doubles the 2-adic valuation at every step, so `f^[j](x) = 0` for every `x ∈ I_l` and `j ≥ l + 1` (`tentMap_two_dyadic_collapse`). In `TentMapAttack.lean`, we prove the PRG break via two complementary PPT distinguishers: `tentDistinguisher` (exploiting the bit-`n` collapse with exact advantage `1/2`) and `tentAttackDistinguisher` (executing the interval-shrinking inverter `tentWordInvert` and re-running the generator, achieving advantage at least `1 - 2^n / 2^(ℓ n)`).
- **Section 4 tie-breaking convention (`main.tex:402-417`, `arXiv:2405.03038`)**: Equations (7)–(8) define `h^i(x₀, …, x_{N-1})` by cases `r if f^i(x_r) = min_j f^i(x_j)` without specifying tie-breaking when two coordinates achieve the same minimum. In `HardProblem.lean`, `parallelMinIndex` adopts canonical least-index tie-breaking (`parallelMinIndex_le_of_isMin`), which agrees with Equations (7)–(8) on every strict minimum (`parallelMinIndex_eq_of_strictMin`) and is invariant under strictly increasing conjugacies (`parallelMinIndex_conj_strictMono`).

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.Crypto.Negligible`, `Cslib.ProbComp`, `Cslib.PolynomiallyBounded`.
- **`CslibFrontier`**: `Cslib.Crypto.OneWay`, `Cslib.Crypto.OneWayPermutation`, `Cslib.Crypto.PseudorandomGenerator`, `Cslib.Crypto.ComputationallyIndistinguishable`, `Cslib.Crypto.generatorEnsemble`, `Cslib.Crypto.inversionGame`, `Cslib.Crypto.PRG.Generator`, `Cslib.Crypto.PRG.nextBitPredictor`, `Cslib.Crypto.PRG.predictionTest`, `Cslib.Crypto.OneWay.exists_pseudorandomGenerator` (HILL theorem), `Cslib.Crypto.PRGStretch.pseudorandomGenerator`, `Cslib.Crypto.not_oneWay_of_inverse`, `Cslib.Probability.IsPPT`, `Turing.MultiTapeTM.ComputableInPolyTime`, `Cslib.BitString.uniformList`, `Cslib.BitString.binaryValue`, `Cslib.BitString.lowBits`, `Cslib.BitString.listRow`.
- **`Mathlib`**: real interval order/topology (`Set.Icc`, `Set.OrdConnected`, `intermediate_value_Icc`), `Function.periodicPts`, `Nat.fib`, asymptotic limits, and `Finset` / `Fintype` combinatorics.
