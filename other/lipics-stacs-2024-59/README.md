# Lower Bounds for Set-Blocked Clauses Proofs

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.STACS.2024.59`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emre Yolcu, *"Lower Bounds for Set-Blocked Clauses Proofs"* (LIPIcs STACS 2024), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Lower Bounds for Set-Blocked Clauses Proofs*
- **Author(s)**: Emre Yolcu
- **Copyright**: Copyright © Emre Yolcu (retained under CC BY 4.0).
- **Source**: `lipics-stacs-2024-59`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.59; LIPIcs STACS 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper proves exponential lower bounds for the propositional proof system `SBC⁻` (set-blocked clauses without new variables) and uses guarded extension variables to separate both `RAT⁻` (resolution asymmetric tautologies without new variables) and `GER⁻` (generalized extended resolution without new variables) exponentially from `SBC⁻`:

1. **Theorem 1 / Theorem 18** (`Papers.lipics_stacs_2024_59.bphp_sbcMinus_lower_bound`): Any `SBC⁻` proof of the bit pigeonhole principle `BPHP_{2^k}` has size at least `2^(2^k / 64)`.
2. **Theorem 2 / Theorem 24** (`Papers.lipics_stacs_2024_59.theorem2_ratMinus_exp_sep_sbcMinus`, `Papers.lipics_stacs_2024_59.theorem24_ratMinus_sbcMinus_bphp`): Applying the guarded-variable transformation `𝒢` to `BPHP_n` yields a polynomial-size family of unsatisfiable CNF formulas admitting polynomial-size `RAT⁻` proofs while requiring `2^(Ω(n))`-size `SBC⁻` proofs.
3. **Theorem 3 / Theorem 28** (`Papers.lipics_stacs_2024_59.theorem3_gerMinus_exp_sep_sbcMinus`, `Papers.lipics_stacs_2024_59.theorem28_gerMinus_sbcMinus_bphp`): Applying the guarded-variable transformation `𝒦` to `BPHP_n` yields a polynomial-size family of unsatisfiable CNF formulas admitting polynomial-size `GER⁻` proofs while requiring `2^(Ω(n))`-size `SBC⁻` proofs.

The formalization builds on `Cslib.Logic.PL.Literal` and `Cslib.Logic.PL.ClauseSet` from `Cslib` / `CslibFrontier` (`CslibFrontier.Logics.Propositional.ClauseSet.Basic`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/lipics-stacs-2024-59/Basic.lean` | Clauses, CNF formulas, literal-set negation, `clauseDisjFormula`, formula projection `proj` (Definition 20), partial assignments, restrictions, satisfiability, and redundancy. |
| `Papers/lipics-stacs-2024-59/Resolution.lean` | Generic clause-addition proof sequences, Resolution (Definition 4), restriction closure (Lemma 5), unit propagation, and refutation completeness. |
| `Papers/lipics-stacs-2024-59/ProofSystems.lean` | `ER`, `BC`, `RAT`, `SBC`, `GER` and `-` variants (Definitions 6–14), soundness, `SBC⁻` reordering (Lemma 15), and projection characterizations (Lemmas 21–22). |
| `Papers/lipics-stacs-2024-59/ERNormalization.lean` | Normalization of `ER` proofs (`pᵢ ≠ qᵢ` and variable-scope discipline `var(pᵢ), var(qᵢ) ⊆ var(Γ) ∪ {x₁, …, xᵢ₋₁}`) and injective variable relabeling for `ER` and `SBC⁻`. |
| `Papers/lipics-stacs-2024-59/BitPigeonhole.lean` | Bit pigeonhole principle `BPHP k`, partial matchings, pigeon-width lower bounds for resolution (Lemma 16) and set-blocked clauses (Lemma 17), and the exponential `SBC⁻` lower bound (Theorems 1 & 18). |
| `Papers/lipics-stacs-2024-59/UnaryPHP.lean` | Cook's polynomial-size `ER` refutation of the unary pigeonhole principle `unaryPHP` (`16 * (m + 1)^4` clauses). |
| `Papers/lipics-stacs-2024-59/BitPigeonholeER.lean` | Natural-number embedding `BPHPNat k` and its unconditional polynomial-size `ER` proof (`256 * (2^k + 2)^4 * (k + 1)` clauses). |
| `Papers/lipics-stacs-2024-59/RATSeparation.lean` | Canonical minimum normalized `ER` proof, shared `SBC⁻` restriction engine, `𝒢(Γ)` (Equation 1), Lemmas 19 & 23, and Theorems 24 & 2. |
| `Papers/lipics-stacs-2024-59/GERSeparation.lean` | `V_m(Γ)`, `W_m(Γ)`, `ℐ_m(Γ)` (Equation 2), `𝒦(Γ)`, Lemma 25, Claim 27, Lemma 26, and Theorems 28 & 3. |
| `Papers/lipics-stacs-2024-59.lean` | Root umbrella module re-exporting all submodules with private joint non-vacuity checks. |

## Source-to-Lean Coverage

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 4 (Resolution proof & `size_R`) | `IsResolvent`, `IsWeakening`, `IsResStep`, `IsResProof`, `sizeRes` | `Resolution` |
| Lemma 5 (Closure of resolution under restrictions) | `isResProof_restrict`, `sizeRes_restrict_le` | `Resolution` |
| Definitions 6–8 (Extension & `ER`) | `extTriple`, `IsExtSeq`, `extFormula`, `IsExtension`, `IsERProof`, `sizeER` | `ProofSystems` |
| Definition 9 (`BC`) | `IsBCFor`, `IsBC` | `ProofSystems` |
| Definition 10 (`RAT`) | `UnitPropDerives`, `IsRATFor`, `IsRAT` | `ProofSystems` |
| Definition 11 (`SBC`) | `IsSBCFor`, `IsSBC` | `ProofSystems` |
| Definition 12 (`BC`, `RAT`, `SBC`, `BC⁻`, `RAT⁻`, `SBC⁻`) | `IsBCProof`, `IsRATProof`, `IsSBCProof`, `IsBCMinusProof`, `IsRATMinusProof`, `IsSBCMinusProof`, `sizeBC`, `sizeRAT`, `sizeSBC`, `sizeBCMinus`, `sizeRATMinus`, `sizeSBCMinus` | `ProofSystems` |
| Definitions 13–14 (Blocked extension, `GER`, `GER⁻`) | `IsBlockedExt`, `IsGERProof`, `IsGERMinusProof`, `sizeGER`, `sizeGERMinus` | `ProofSystems` |
| Lemma 15 (`SBC⁻` reordering) | `IsSBCSeq`, `sbcMinus_reorder`, `sbcMinus_of_sbcSeq_resProof` | `ProofSystems` |
| Bit pigeonhole principle `BPHP_n` & pigeon-width | `BPHP`, `isFormula_BPHP`, `not_satisfiable_BPHP`, `pigeonWidth`, `maxPigeonWidth`, `PartialMatching` | `BitPigeonhole` |
| Lemma 16 (`[2, Lemma 5.2]` resolution pigeon-width lower bound) | `res_pigeonWidth_ge_of_partialMatching` | `BitPigeonhole` |
| Lemma 17 (`SBC` pigeon-width lower bound on `BPHP_n`) | `sbc_pigeonWidth_bphp` | `BitPigeonhole` |
| Theorem 18 & Theorem 1 (`SBC⁻` exponential lower bound on `BPHP_n`) | `bphp_sbcMinus_lower_bound`, `bphpNat_sbcMinus_lower_bound` | `BitPigeonhole`, `BitPigeonholeER` |
| Section 4 `ER` normalization & `BPHP_n` polynomial `ER` upper bound | `IsNormalizedERProof`, `erProof_normalize`, `exists_minNormalizedERProof`, `unaryPHP_er_refutation`, `bphpNat_er_upper_bound` | `ERNormalization`, `UnaryPHP`, `BitPigeonholeER` |
| Equation (1) & Lemma 19 (`RAT⁻` upper bound on `𝒢(Γ)`) | `guardG`, `sizeRATMinus_guardG_le_sizeER` | `RATSeparation` |
| Definition 20 (Projection `proj_p(Γ)`) | `proj` | `Basic` |
| Lemma 21 (`BC` projection characterization) | `isBCFor_iff_sat_proj` | `ProofSystems` |
| Lemma 22 (`SBC` projection property) | `sat_proj_of_isSBCFor`, `not_mem_of_unsat_proj_of_isSBCFor` | `ProofSystems` |
| Lemma 23 (`SBC⁻` lower bound on `𝒢(Γ)`) | `sizeSBCMinus_le_guardG` | `RATSeparation` |
| Theorem 24 & Theorem 2 (`RAT⁻` vs `SBC⁻` separation) | `theorem24_ratMinus_sbcMinus_bphp`, `sepFamilyRAT`, `theorem2_ratMinus_exp_sep_sbcMinus` | `RATSeparation` |
| Equation (2) & Lemma 25 (`GER⁻` upper bound on `ℐ_m(Γ)`) | `guardV`, `guardW`, `guardI`, `sizeGERMinus_guardI_le_sizeER` | `GERSeparation` |
| Claim 27 & Lemma 26 (`SBC⁻` lower bound on `ℐ_m(Γ)`) | `betaPrimeAssign`, `claim27_betaPrime_sat`, `min_le_sizeSBCMinus_guardI` | `GERSeparation` |
| Theorem 28 & Theorem 3 (`GER⁻` vs `SBC⁻` separation) | `guardM`, `guardK`, `theorem28_gerMinus_sbcMinus_bphp`, `sepFamilyGER`, `theorem3_gerMinus_exp_sep_sbcMinus` | `GERSeparation` |

## Formalization Notes

- **Power-of-two parameterization of `BPHP_n`**: Following Section 3 of the paper, `BPHP k` encodes `2^k + 1` pigeons mapped into `2^k` holes using `k`-bit binary strings. For Theorems 2 and 3, the explicit separating families `sepFamilyRAT n` and `sepFamilyGER n` index `k = max 1 (Nat.clog 2 n)`, giving `n ≤ 2^k ≤ 2n` for every `n ≥ 1`, with explicit polynomial formula and `RAT⁻`/`GER⁻` proof size bounds alongside the exponential `2^(n / 64)` `SBC⁻` lower bound.
- **Self-contained proofs of cited external results**: Rather than assuming external citations as axioms, the formalization proves both external results invoked by the paper directly under standard Lean axioms: (i) the resolution pigeon-width lower bound of Buss and Thapen (Lemma 16 / [2, Lemma 5.2]) via a partial-matching game invariant in `BitPigeonhole.lean`, and (ii) a polynomial-size `ER` refutation of `BPHPNat k` (replacing the citation to [2, Theorem 4.4] via `SPR⁻` simulation) by combining a binary-to-unary prefix-tree extension translation (`BitPigeonholeER.lean`) with Cook's polynomial-size `ER` refutation of the unary pigeonhole principle (`UnaryPHP.lean`).
- **Variable universe for `ℐ_m(Γ)`**: In Section 4.2, fresh guard variables `y_1, …, y_m, z_1, …, z_m ∉ var(Γ ∪ Λ)` are chosen over `ℕ` (`guardY`, `guardZ` above `baseFreshVar Γ`), matching the paper's convention of an infinite supply of propositional variables `V`.
