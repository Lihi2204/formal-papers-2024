# Formalization of *A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary Differential Equations*

Complete, unconditional Lean 4 formalization of Melissa Antonelli, Arnaud Durand, and Juha Kontinen's MFCS 2024 paper characterizing the uniform and non-uniform circuit complexity classes $\mathrm{FAC}^{0}$ and $\mathrm{FTC}^{0}$ via discrete length-indexed ordinary differential equations ($\ell\text{-ODE}_{1}$, $\ell\text{-ODE}_{2}$, $\ell\text{-ODE}_{2}^{*}$, $\ell\text{-ODE}_{1}^{*}$, $\ell\text{-ODE}_{3}$), proved strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary Differential Equations*
- **Author(s)**: Melissa Antonelli, Arnaud Durand, Juha Kontinen
- **Copyright**: Copyright © Melissa Antonelli, Arnaud Durand, Juha Kontinen (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2024-10`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2024.10; LIPIcs MFCS 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Paper-to-Lean Mapping

| Paper Reference | Description | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Notation 1, Defs. 1–4, 7 | Binary length `ℓ`, `bitOf`, `α`, `s₀`, `s₁`, `#`, `÷2`, `sg`, `BRN`/`CRN`, Clote algebras `A₀` / `TC⁰` | `binLen`, `bitOf`, `alpha`, `s0`, `s1`, `smash`, `div2`, `sgNat`, `bcount`, `InCloteAlg`, `InA0`, `InTC0` | `Basic.lean`, `Algebras.lean` |
| Defs. 10, 14, 16, 23, 25; Ex. 5; Rems. 11, 13 | Length-ODE schemas `ℓ-ODE₁`, `ℓ-ODE₂`, `ℓ-ODE₂*`, `ℓ-ODE₁*`, `ℓ-ODE₃` and closed forms | `lengthODE1`, `lengthODE2`, `lengthODE1Star`, `lengthODE3`, `lengthODE2_eq_sum`, `lengthODE2_zero_k`, `lengthODE3_eq_div` | `Basic.lean` |
| Secs. 3.2–3.3 | Discrete-ODE algebras `ACDL`, `ACDL₁`, `TCDL`, `TCDL*`, `TCDL₁*` and algebraic equivalences | `InACDL`, `InACDL1`, `InTCDL`, `InTCDLStar`, `InTCDL1Star`, `inA0_iff_inACDL`, `inACDL_iff_inACDL1`, `inTC0_iff_inTCDL`, `inTC0_iff_inTCDLStar`, `inTCDLStar_iff_inTCDL1Star` | `Algebras.lean`, `CloteArith.lean`, `CloteEquiv.lean`, `ThresholdAlgebras.lean`, `ThresholdConverse.lean` |
| Sec. 2.1, Defs. 1–3 | First-order uniform and non-uniform `FAC⁰` / `FTC⁰`, bridge to `Cslib.Circuits.Circuit` | `ArithTerm`, `ArithFormula`, `LayeredCircuit`, `LayeredCircuitFam`, `IsFOUniform`, `InFAC0`, `InFTC0`, `InNonUniformFAC0`, `InNonUniformFTC0`, `toCslibACCircuit` | `CircuitModel.lean` |
| Props. 12, 15, 20 | Closure of `FAC⁰` and `FTC⁰` under `ℓ-ODE₁` and `ℓ-ODE₂` | `inFAC0_lengthODE1`, `inFAC0_lengthODE2`, `inFTC0_lengthODE2`, `inNonUniformFAC0_lengthODE2`, `inNonUniformFTC0_lengthODE2` | `CircuitODE2.lean`, `CircuitODE2Eval.lean`, `CircuitODE2Uniform.lean` |
| Props. 17, 21 | Closure of `FAC⁰` and `FTC⁰` under `ℓ-ODE₃` | `inFAC0_lengthODE3`, `inFTC0_lengthODE3`, `inNonUniformFAC0_lengthODE3`, `inNonUniformFTC0_lengthODE3` | `CircuitODE3.lean` |
| Theorem 8 | Clote's characterization `A₀ = FAC⁰` | `inA0_iff_inFAC0` | `MainTheorems.lean` |
| Theorem 18 | Main characterization `ACDL = FAC⁰` | `inACDL_iff_inFAC0`, `inFAC0_of_inACDL`, `inACDL_of_inFAC0` | `MainTheorems.lean`, `CircuitSoundness.lean`, `DirectCompleteness.lean` |
| Corollary 19 | Alternative characterization `ACDL₁ = FAC⁰` | `inACDL1_iff_inFAC0` | `MainTheorems.lean` |
| Theorem 22 & Corollary 26 | Threshold characterizations `TCDL = TCDL* = TCDL₁* = TC⁰ = FTC⁰` | `inTCDL_iff_inFTC0`, `inTCDLStar_iff_inFTC0`, `inTCDL1Star_iff_inFTC0`, `inTC0_iff_inFTC0` | `MainTheorems.lean` |
| Props. 28, 31; Rems. 27, 30 | Non-uniform characterizations `ACDL_C = non-uniform FAC⁰` and `TCDL_C = non-uniform FTC⁰` | `inACDLWith_iff_inNonUniformFAC0`, `inTCDLWith_iff_inNonUniformFTC0`, `inACDLWith_of_computes`, `inTCDLWith_of_computes`, `inNonUniformFAC0_of_inACDLWith`, `inNonUniformFTC0_of_inTCDLWith` | `MainTheorems.lean`, `DirectCompleteness.lean`, `CircuitSoundness.lean` |
| Ex. 24 & Separations | Unconditional separations `FAC⁰ ⊊ FTC⁰`, `ACDL ⊊ TCDL*`, `bcount ∉ ACDL`, `mul ∉ ACDL` | `bcount_not_inFAC0`, `bcount_not_inACDL`, `mul_not_inACDL`, `mul_not_inFAC0`, `inFAC0_ssubset_inFTC0`, `inACDL_ssubset_inTCDLStar`, `inA0_ssubset_inTC0` | `CircuitModel.lean`, `MainTheorems.lean` |

## Formalization Notes

During formalization, several minor notational and boundary-case conventions from the paper were made explicit so that every recurrence and circuit construction is total and well-founded:

1. **Base case of `BRN` / `CRN` at `x = 0`**: Since `s₀(0) = 2 · 0 = 0` is a fixed point, the `s₀` recurrence branch must apply only to strictly positive `x` (equivalently, recursion on `binLen x` using `x / 2` for `x > 0`), leaving `x = 0` to the base case `g(y)`. Witnessed by `Papers.lipics_mfcs_2024_10.witness_note_brn_crn_zero`.
2. **Right-shift exponent in `ℓ-ODE₃`**: Evaluating the length-indexed right-shift ODE `f(0, y) = g(y)`, `f(x, y) = ⌊f(⌊x/2⌋, y) / 2⌋` for `x > 0` yields `g(y) / 2 ^ ℓ(x)` (not `g(y) / 2 ^ (ℓ(x) - 1)`), as verified at `x = 1, g(y) = 2` where `lengthODE3 (fun _ ↦ 2) ![1] = 1`. Witnessed by `Papers.lipics_mfcs_2024_10.witness_note_ode3_exponent`.
3. **Side condition vs. unrestricted `ℓ-ODE₂*` when `k(y) = 0`**: When `k(y) = 0`, `2 ^ ℓ(k(y)) = 2 ^ 0 = 1`, so the recurrence sums `h(α(u), y)` over `u < ℓ(x)` without shifting. Under the `ACDL` side condition `h(x, y) ≠ 0 → k(y) ≠ 0`, this branch adds `0`, keeping `ℓ-ODE₂` inside `FAC⁰`; dropping the side condition yields `ℓ-ODE₂*` and elevates the algebra to `FTC⁰`. Witnessed by `Papers.lipics_mfcs_2024_10.witness_note_ode2_zero_k`.
4. **Population count `bcount` via `ℓ-ODE₂*` (Example 24)**: Because the length-ODE evaluates `h` at the length-index proxy `α(u) = 2 ^ u - 1` (whose bit `0` is `1` for every `u ≥ 1`), defining `bcount(x)` via `ℓ-ODE₂*` passes `x` both as the recursion variable and as a parameter so the step function reads `bitOf y (binLen u)` (rather than reading the proxy argument itself). Witnessed by `Papers.lipics_mfcs_2024_10.witness_note_bcount_example24`.
5. **Layer-0 negation and gate indexing (Section 3.4.1)**: Our `LayeredCircuit` represents input literals and their negations directly at layer `0` (`.input pos` and `.not pos`), with oracle predicates `circGate0In`, `circGate0Not`, and `circGate0ConstTrue`, avoiding an off-by-one shift or an extra negation layer. Witnessed by `Papers.lipics_mfcs_2024_10.witness_note_sec341_layer0_not`.
6. **Strict majority convention (Section 3.4.2)**: Threshold gates `.maj` evaluate to `true` iff `2 · (#true inputs) > (#total inputs)` (strict majority), matching standard `TC⁰` majority semantics and aligning with `bcount`-based simulation in `DirectCompleteness.lean`. Witnessed by `Papers.lipics_mfcs_2024_10.witness_note_sec342_majority_strict`.
7. **Bounded minimum on empty domains (Lemma 29)**: When `{i < B : h(i, x) ▷ j}` is empty, our `boundedMin` operator returns `0` (total on `ℕ`), matching its construction in `DirectCompleteness.lean` (`inODEAlg_boundedMin` guards emptiness via `hasAny`). Witnessed by `Papers.lipics_mfcs_2024_10.witness_note_lemma29_empty_domain`.
8. **`FO(≤, +, ×, BIT)`-uniformity vs. Dlogtime-uniformity (Definition 6)**: The paper defines `FAC⁰` and `FTC⁰` using Dlogtime-uniformity; our `LayeredCircuitFam.IsFOUniform` formalizes the standardly equivalent `FO(≤, +, ×, BIT)`-uniformity (Barrington–Immerman–Straubing 1990), specifying `ArithFormula` predicates for output width (`outLt`), layer-0 literals/constants (`gate0In`, `gate0Not`, `gate0ConstTrue`), internal gate types (`gateLayerIsAnd`, `gateLayerIsOr`), and layer-to-layer adjacency (`edgeFormula`).
9. **Generalization of `circ_C` beyond strict alternating normal form (Section 3.4)**: Rather than restricting `circOfFamily` to circuits in strict alternating `.or`/`.and` normal form (`IsACNormalForm`, `IsTCNormalForm`), `DirectCompleteness.lean` defines `circOfFamily` for arbitrary `LayeredCircuitFam` circuits (with explicit `gateLayerAnd`, `gateLayerOr`, and `gate0ConstTrue` oracle predicates), proving Proposition 28 for any `IsPureAC` family and Proposition 31 for any `LayeredCircuitFam`.

## Module Structure

- `Papers/lipics-mfcs-2024-10.lean`: Umbrella module importing all 18 submodules.
- `Papers/lipics-mfcs-2024-10/Basic.lean`: Binary arithmetic, `binLen`, `bitOf`, `alpha`, `bcount`, `BRN`/`CRN`, discrete length-ODE definitions and closed-form solutions.
- `Papers/lipics-mfcs-2024-10/Algebras.lean`: Unified `InCloteAlg` and `InODEAlg` inductive definitions for `A₀`, `TC⁰`, `ACDL`, `ACDL₁`, `TCDL`, `TCDL*`, `TCDL₁*`, `ACDL_C`, `TCDL_C`.
- `Papers/lipics-mfcs-2024-10/CloteArith.lean`: Carry/borrow-lookahead arithmetic and bounded quantifiers inside Clote's `A₀`.
- `Papers/lipics-mfcs-2024-10/CloteEquiv.lean`: Purely algebraic equivalences `A₀ = ACDL = ACDL₁` and `TC⁰ = TCDL`.
- `Papers/lipics-mfcs-2024-10/ThresholdAlgebras.lean` & `ThresholdConverse.lean`: Equivalences `TC⁰ = TCDL = TCDL* = TCDL₁*`.
- `Papers/lipics-mfcs-2024-10/CircuitModel.lean`: `ArithTerm`, `ArithFormula`, `LayeredCircuit`, `LayeredCircuitFam`, `IsFOUniform`, `InFAC0`, `InFTC0`, non-uniform classes, `Cslib` compiler, and `bcount ∉ FAC⁰`.
- `Papers/lipics-mfcs-2024-10/DirectCompleteness.lean`: Completeness directions (`FAC⁰ ⊆ ACDL`, `FTC⁰ ⊆ TCDL*`, non-uniform Propositions 28 & 31).
- `Papers/lipics-mfcs-2024-10/CircuitCombinators.lean`, `CircuitSimulation.lean`, `CircuitArith.lean`, `CircuitComp.lean`, `CircuitODE3.lean`, `CircuitODE2.lean`, `CircuitODE2Eval.lean`, `CircuitODE2Uniform.lean`: Uniform and non-uniform circuit simulations of all basic functions, arithmetic, composition, `ℓ-ODE₃`, `ℓ-ODE₂`, and `ℓ-ODE₁`.
- `Papers/lipics-mfcs-2024-10/CircuitSoundness.lean`: Soundness theorems `ACDL ⊆ FAC⁰`, `TCDL* ⊆ FTC⁰`, and Remark 30 (`ACDL_C ⊆ non-uniform FAC⁰`, `TCDL_C ⊆ non-uniform FTC⁰`).
- `Papers/lipics-mfcs-2024-10/MainTheorems.lean`: All headline characterization theorems, unconditional separations, joint non-vacuity witness, and source-note witnesses.
