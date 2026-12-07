# Fast Private Location-based Information Retrieval Over the Torus (`arXiv:2407.19871`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Fast Private Location-based Information Retrieval Over the Torus*
- **Author(s)**: Joon Soo Yoo, Mi Yeon Hong, Ji Won Heo, Kang Hoon Lee, Ji Won Yoon
- **Copyright**: Copyright © 2024 Joon Soo Yoo, Mi Yeon Hong, Ji Won Heo, Kang Hoon Lee, Ji Won Yoon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19871 (`arXiv:2407.19871v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, algorithms, homomorphic correctness
results, and circuit complexity bounds of Yoo, Hong, Heo, Lee, and Yoon (`arXiv:2407.19871`)
in Lean 4 under standard Lean axioms. All declarations live in `namespace Papers.arxiv_2407_19871`
and build directly on canonical upstream carriers:

- **Real Torus (`Mathlib`)**: `UnitAddCircle = AddCircle (1 : ℝ)` (`ℝ / ℤ`) and
  `QuotientAddGroup.equivIcoMod` from `Mathlib.Topology.Instances.AddCircle.Real`.
- **Circuits & Homomorphisms (`Cslib` / `CslibFrontier`)**: `Cslib.BitString`,
  `Cslib.BitString.equivFin`, `Cslib.BitString.equivBitVec`, `Cslib.Circuits.Signature`,
  `Cslib.Circuits.Interpretation`, `Cslib.Circuits.Homomorphism`, `Cslib.Circuits.Circuit`,
  `Circuit.map_eval`, and weighted parallel depth `Circuit.depthWith`.

Empirical C++ benchmark timings, hardware memory footprints, and security parameter estimation
via the lattice estimator (Sections 5.1 and 5.2 empirical tables and figures) are experimental
measurements outside the scope of formal proof.

## Module Map & Formalized Results

| Module | Source Coverage (`main.tex`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| [`TLWE.lean`](Papers/arxiv_2407_19871/TLWE.lean) | §2.1–2.2 (`L202–228`), Alg. 1 (`alg:preprocess`, `L248–265`) | `TLWESample`, `encodeBit_eq_formula`, `phase`, `decrypt_eq_of_encrypts`, `nearest_plaintext_iff`, `preprocessTable_encrypts`, `preprocessTable_decrypt`, `phase_homAndRaw`, `liftPhase_homAndRaw_spec`, `homAndRaw_boundary_zero`, `liftPhase_homXorRaw_spec`, `liftPhase_homXnorRaw_spec`, `homMuxCombine_encrypts`, `GateBootstrap`, `homAnd_encrypts`, `homXor_encrypts`, `homXnor_encrypts`, `homMux_encrypts` |
| [`FixedPoint.lean`](Papers/arxiv_2407_19871/FixedPoint.lean) | §4.1 (`L271–276`), §4.2 (`L289–291,314`), §4.3 (`L376,408,411`) | `unsignedVal`, `signedVal`, `flipMsb`, `unsignedVal_flipMsb`, `signedVal_lt_iff_unsignedVal_flipMsb_lt`, `fixedPointVal_lt_iff`, `signedVal_encodeSigned`, `gps_range_representable`, `BoundingBox`, `BoundingBox.contains_iff_fixedPoint`, `PairwiseDisjoint` |
| [`TFHECircuit.lean`](Papers/arxiv_2407_19871/TFHECircuit.lean) | §2.2, §4.2–4.4, §5.2 (`L522`) | `TFHEOp`, `tfheSignature`, `tfheBoolInterp`, `tfheHomInterp`, `sampleHom`, `decryptHom`, `eval_tfheHomInterp_encrypts`, `decrypt_eval_tfheHomInterp`, `opBootCost`, `circuitBootCost` |
| [`Comparison.lean`](Papers/arxiv_2407_19871/Comparison.lean) | §4.2, Alg. 2 (`alg:homcomps`, `L277–315`) | `homCompStepCircuit`, `unsignedCompSCircuit`, `eval_unsignedCompSCircuit_bool`, `eval_unsignedCompSCircuit_eq_false`, `eval_unsignedCompSCircuit_msdp`, `homCompSCircuit`, `eval_homCompSCircuit_bool`, `eval_homCompSCircuit_fixedPoint`, `circuitBootCost_homCompSCircuit`, `homCompS_hom_decrypt`, `homCompLECircuit`, `eval_homCompLECircuit_bool`, `homCompLE_hom_decrypt` |
| [`LocPIR.lean`](Papers/arxiv_2407_19871/LocPIR.lean) | §4.3–4.4, Algs. 3–5 (`alg:locpir`, `alg:bitAND`, `alg:homxor`, `L335–438`), §5.2 (`L522,557`) | `bitwiseAndCircuit`, `eval_bitwiseAndCircuit_bool`, `bitwiseAnd_hom_decrypt`, `homAddXorCircuit`, `eval_homAddXorCircuit_bool_of_unique`, `homAddXor_hom_encrypts_of_unique`, `boxValidateCircuit`, `locPIRCircuit`, `eval_locPIRCircuit_bool_of_mem`, `eval_locPIRCircuit_bool_of_not_mem`, `locPIR_end_to_end_of_mem`, `locPIR_end_to_end_of_not_mem`, `circuitBootCost_locPIRCircuit`, `circuitBootCost_locPIRCircuit_stages`, `bootCost_locPIRCircuit_bounds`, `depthWith_locPIRCircuit_le` |
| [`Witnesses.lean`](Papers/arxiv_2407_19871/Witnesses.lean) | §4.3 (`L408`), §5 Table 1 (`L446–478`), §5.1 (`L501–518`) | `illustrativeBoxes_pairwiseDisjoint`, `illustrative_nonvacuity_out_of_box`, `illustrative_nonvacuity_in_box`, `covidBoxes_pairwiseDisjoint`, `covid_bootCost_counts`, `covid_seoul_end_to_end_nonvacuity` |

## Formalization Notes

Three minor statement and pseudocode discrepancies were encountered in the compiled LaTeX
source (`main.tex`, `arXiv:2407.19871`). For each item, a
compiling counterexample theorem under standard Lean axioms is included alongside the repaired
formalization and all downstream results.

1. **Swapped `HomCompLE` arguments in Algorithm 3 (`alg:locpir`, `main.tex:347,351` vs. `main.tex:314`)**:
   Section 4.2 (`main.tex:314`) defines `HomCompLE(c₁, c₂)` by negating `HomCompS(c₁, c₂)`,
   which computes `¬(x₁ < x₂)`, i.e. `x₁ ≥ x₂`. Algorithm 3 (`main.tex:347,351`) invokes
   `HomCompLE(x_{i,1}, Enc(x), PK)` and `HomCompLE(y_{i,1}, Enc(y), PK)`, which under the
   Section 4.2 definition tests `x_{i,1} ≥ x` (`x ≤ x_{i,1}`) and `y_{i,1} ≥ y` (`y ≤ y_{i,1}`)
   rather than `x ≥ x_{i,1}` and `y ≥ y_{i,1}`. On the paper's illustrative bounding box
   `[37.4, 37.6) × [126.8, 127.1)` (`main.tex:408`) quantized at `l = 16` (`7` fractional bits),
   `Papers.arxiv_2407_19871.boxValidateLiteral_counterexample_interior` proves that the
   literal call order rejects the interior point `(37.5, 127.0)`, and
   `Papers.arxiv_2407_19871.boxValidateLiteral_counterexample_exterior` proves that it
   accepts the exterior point `(37.0, 126.0)`. Swapping the arguments to
   `HomCompLE(Enc(x), x_{i,1}, PK)` and `HomCompLE(Enc(y), y_{i,1}, PK)` in
   `boxValidateCircuit` and `locPIRCircuit` restores exact `[x_{i,1}, x_{i,2}) × [y_{i,1}, y_{i,2})`
   membership for all downstream theorems.

2. **Loop assignment target in Algorithm 5 (`alg:homxor`, `main.tex:430,434`)**:
   Line 430 of Algorithm 5 writes `S_i[j] ← HomXOR(S[j], S_i[j], PK)` and line 434 returns
   `S`, leaving the accumulator `S` at its initial all-zero value `[Enc(0), ..., Enc(0)]`.
   `Papers.arxiv_2407_19871.homAddXorLiteral_eq_zero` proves that the literal pseudocode
   returns all zeros for every input, and
   `Papers.arxiv_2407_19871.homAddXorLiteral_counterexample` exhibits a single nonzero
   3-bit service `S₀ = 101₂` where the literal output differs from `S₀`. Updating line 430
   to write `S[j] ← HomXOR(S[j], S_i[j], PK)` (matching the prose formula
   `S₁[j] ⊕ ... ⊕ S_N[j]` on `main.tex:413` and `S ← HomSum(S, S_i, PK)` on `main.tex:367`)
   yields `homAddXorCircuit` and full `LocPIR` correctness.

3. **Validation-stage complexity bound (`main.tex:522` vs. Table 2 `main.tex:499`)**:
   Section 5.2 (`main.tex:522`) states that the validation step requires `O(N + m)` evaluations.
   While the bounding-box validation gates alone (Algorithm 3 lines 356–361) use `3 N`
   `HomAND` gates (which is `O(N)`), the full `Validation` stage grouped in Table 2
   (`main.tex:499`, including service validation `bitwiseAND` on line 364 across all `N`
   boxes) requires `3 N + N m = N (m + 3)` `HomAND` gates (`circuitBootCost_locPIRCircuit_stages`).
   `Papers.arxiv_2407_19871.validation_stage_not_add_linear` proves
   `¬ ∃ C : ℕ, ∀ N m : ℕ, N * (m + 3) ≤ C * (N + m)`. The paper's overall complexity bound
   `O(N(m + l))` remains valid and is proved tightly in `bootCost_locPIRCircuit_bounds`:
   `2 N (l + m) ≤ N (12 l + 2 m + 3) ≤ 15 N (l + m)` for all `l ≥ 1`.
