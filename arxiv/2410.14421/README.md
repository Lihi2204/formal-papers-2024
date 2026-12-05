# Fair Division in a Variable Setting (`arXiv:2410.14421`)

Lean 4 formalization of *Fair Division in a Variable Setting* by Harish Chandramouleeswaran, Prajakta Nimbhorkar, and Nidhi Rathi (`arXiv:2410.14421v1`), developed in `namespace Papers.arxiv_2410_14421` and verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Fair Division in a Variable Setting*
- **Author(s)**: Harish Chandramouleeswaran, Prajakta Nimbhorkar, Nidhi Rathi
- **Copyright**: Copyright © 2024 Harish Chandramouleeswaran, Prajakta Nimbhorkar, Nidhi Rathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14421 (`arXiv:2410.14421v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the definitions, algorithms, upper and lower transfer-complexity bounds, PSPACE-completeness proofs, and appendix constructions of `arXiv:2410.14421v1` (`main.tex`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with four collegial source clarifications and sharp repairs documented in [Formalization Notes](#formalization-notes) below:

1. **Identical valuations — goods (Section 4) and chores (Appendix A):** Exact formalization of Algorithm 1 and Algorithm 3 for arbitrary identical monotone/antitone valuations, exact goods/chores negation duality, sharp `≤ m / n` (uniform/binary, with tightness) and `≤ m / 2` (general identical additive) transfer bounds, and compiling counterexamples to the unrestricted `m / n` bound for general identical additive weights.
2. **Orientations under graphical additive binary valuations (Section 5):** All three structural properties of the envy graph (Lemma 5.1), Algorithm 2's upper bound of at most `K * (n - 1)` valid orientation-preserving transfers where `K` is the maximum EF1-envy of the unhappy agent (Theorem 5.2), and the matching lower bound of at least `n - 1` transfers for `K = 1` on `m = (n² + 3n - 2) / 2` items (Theorem 5.3).
3. **PSPACE-completeness (Theorem 3.7, Section 6 & Problem 3.4):**
   - **Section 6 transfers + exchanges (`thm_pspace`):** Unconditional proof of PSPACE-completeness of Perfect Matching Reconfiguration (`PMRLang`, Definition 6.1) from `Cslib.Complexity.NCL.AndOrNCL`, composed with the exact Section 6 polynomial-time reduction `pmrToEF1` into `EF1RestorationExchangeLang` (plus PSPACE membership via Savitch's theorem).
   - **Problem 3.4 transfers only (`thm_pspace_transfers`):** Direct polynomial-time reduction from `Cslib.Complexity.NCL.AndOrNCLEdge` into `EF1RestorationLang` (single-item transfers preserving near-EF1 and pointwise envy-monotonicity), also proved unconditionally `PSPACEComplete`.
4. **Mixed manna and EFX-restoration (Appendix B):** Full formalization of the Appendix B.1 mixed-manna instance (with both pointwise-valid-transfer impossibility and 1-step unrestricted transfer/exchange witnesses) and the Appendix B.2 EFX dead-end example and parameterized `Ω(m)` lower-bound family.

## Upstream Declarations Reused

- **Indivisible fair division (`Cslib`):** `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation`, `BundleAllocation.ofAssignment`, `BundleAllocation.transferGood`, `BundleAllocation.IsComplete`, `MonotoneValuation`, `AdditiveValuation`, `MonotoneValuation.IsEnvyFree`, `MonotoneValuation.IsEF1`, `MonotoneValuation.IsEFX`.
- **Complexity theory (`Cslib` & `CslibFrontier`):** `Cslib.Complexity.PSPACE`, `Cslib.Complexity.PSPACEHard`, `Cslib.Complexity.PSPACEComplete`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.NCL.AndOrNCL`, `Cslib.Complexity.NCL.AndOrNCLEdge`, `Cslib.Complexity.NCL.AndOrNCL_pspaceHard`, `Cslib.Complexity.NCL.AndOrNCLEdge_pspaceHard`, and multi-tape Turing machine encodings (`enc_structure`), polynomial-time combinators (`ComputableInPolyTime`), and Savitch reachability in `CslibFrontier.Computability.Machines.Turing.MultiTape.*`.

## Module Structure

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2410_14421` | Root export module importing all 17 submodules. |
| `Papers.arxiv_2410_14421.Defs` | Core definitions for goods, chores, negation duality, mixed manna, and EFX. |
| `Papers.arxiv_2410_14421.Identical` | Section 4 (goods) & Appendix A (chores): Algorithms 1 & 3, sharp bounds, and counterexamples. |
| `Papers.arxiv_2410_14421.Orientations` | Section 5: envy-graph properties, Algorithm 2 `K(n - 1)` upper bound, and `n - 1` lower bound. |
| `Papers.arxiv_2410_14421.MixedAndEFX` | Appendix B.1 mixed-manna analysis and Appendix B.2 EFX dead-end & lower bound. |
| `Papers.arxiv_2410_14421.PSPACEInstance` | Explicit `MonotoneBinaryInstance`, languages `EF1RestorationLang` / `EF1RestorationExchangeLang`, and verified Boolean checkers. |
| `Papers.arxiv_2410_14421.PSPACEMembership` | Unconditional PSPACE membership for both restoration languages via Savitch's theorem. |
| `Papers.arxiv_2410_14421.PSPACETransfers` | Polynomial-time reduction `andOrNCLEdgeToEF1` for Problem 3.4 (transfers only). |
| `Papers.arxiv_2410_14421.PSPACETransfersProof` | Completeness, soundness, and `thm_pspace_transfers` for `EF1RestorationLang`. |
| `Papers.arxiv_2410_14421.PMR` | Definition 6.1 (`PMRInstance`, `PMRStep`, `PMRLang`), checkers, and `pmrLang_mem_PSPACE`. |
| `Papers.arxiv_2410_14421.PMRReduction` | Polynomial-time reduction `andOrNCLToPMR` from `AndOrNCL` to `PMRLang`. |
| `Papers.arxiv_2410_14421.PMRClauses` | Clause invariants and structural validity (`buildPMRInst_valid`) for `andOrNCLToPMR`. |
| `Papers.arxiv_2410_14421.PMRStepEdges` | Exact bipartite edge-neighborhood classification for `buildPMRInst`. |
| `Papers.arxiv_2410_14421.PMRComplete` | Completeness (`nclReach_to_pmrReach`) and `ValidPMRState` invariant for `PMR`. |
| `Papers.arxiv_2410_14421.PMRSoundLocked` | Soundness transitions from idle, entered, and locked states in `PMR`. |
| `Papers.arxiv_2410_14421.PMRHardness` | Soundness from rotating states and `pmr_pspaceComplete : PSPACEComplete encPMRInstance PMRLang`. |
| `Papers.arxiv_2410_14421.Section5Reduction` | Exact Section 6 reduction `pmrToEF1` and `computableInPolyTime_pmrToEF1`. |
| `Papers.arxiv_2410_14421.PSPACEExchanges` | Exact Section 6 correctness, `section5_no_valid_transfer`, `section5_alternative_ef1_allocation`, and `thm_pspace`. |

## Paper-to-Lean Mapping

Every declaration below lives in `namespace Papers.arxiv_2410_14421`.

| Paper item (`main.tex:line`) | Lean declaration(s) |
| :--- | :--- |
| Definition 2.1 (`def:graphical`, `main.tex:230`) | `IsGraphical` |
| Definition 2.2 (`def:ef1-envy`, `main.tex:234`) | `Envies`, `EF1Envies`, `IsEF1Happy` |
| Definition 2.3 (`def:ef1`, `main.tex:241`) | `Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation.IsEF1`, `isEF1_iff_forall_isEF1Happy` |
| Definition 2.4 (`def:orientations`, `main.tex:247`) | `IsOrientation` |
| Definition 2.5 (`def:envy_graph`, `main.tex:255`) | `Envies` (directed edge relation of `G_envy(A)`) |
| Definition 3.1 (`def:near-ef1`, `main.tex:264`) | `IsNearEF1`, `isNearEF1_of_isEF1` |
| Definition 3.2 (`def:amount-of-envy`, `main.tex:268`) | `valMinusBest`, `ef1EnvyAmount`, `ef1EnvyAmount_pos_iff`, `isEF1_iff_ef1EnvyAmount_le_zero` |
| Definition 3.3 (`def:valid-op`, `main.tex:278`) | `IsSingleTransfer`, `IsValidTransfer`, `IsSingleExchange`, `IsValidOperation` |
| Problem 3.4 (`def:conn-ef1-restoration`, `main.tex:284`) | `EF1Restorable`, `EF1RestorableWithExchanges`, `EF1RestorationLang`, `EF1RestorationExchangeLang` |
| Theorem 3.5 (`thm:identical`, `main.tex:293`) | `thm_identical_monotone`, `ef1Restorable_of_identical`, `ef1Restorer_card_le_div_of_uniform`, `ef1Restorer_card_le_half_of_additive`, `counterexample_identical_additive_mn_bound` |
| Theorem 3.6 (`thm:orientations`, `main.tex:304`) | `thm_orientations` |
| Theorem 3.7 / Section 6 (`thm:pspace`, `main.tex:311, 549`) | `thm_pspace` (Section 6 transfers + exchanges), `thm_pspace_transfers` (Problem 3.4 transfers only) |
| Algorithm 1 (`algo:EF1_identical`, `main.tex:324`) | `bestGoodOf`, `bestDonor`, `ef1RestorerStep`, `ef1RestorerRun`, `ef1RestorerRun_correct` |
| Lemma 4.1 (`lem:ef1_identical_monotone`, `main.tex:355`) | `lem_ef1_identical_monotone` |
| Lemma 4.2 & Footnote 1 (`lem:ef1_identical_complexity`, `main.tex:396-410`) | `ef1Restorer_card_le_div_of_uniform`, `identical_unit_lower_bound`, `ef1Restorer_card_le_half_of_additive`, `counterexample_identical_additive_mn_bound` |
| Lemma 5.1 (`lem:basic_orientation`, `main.tex:428`) | `lem_basic_orientation_own_bundle`, `lem_basic_orientation_path`, `lem_basic_orientation_acyclic` |
| Algorithm 2 & Theorem 5.2 (`algo:EF1_orientation`, `thm:near-EF1_orientation_upper_bound`, `main.tex:454, 490`) | `orientation_step_progress`, `thm_near_EF1_orientation_upper_bound` |
| Theorem 5.3 (`thm:near-EF1_orientation_lower_bound`, `main.tex:517`) | `thm_near_EF1_orientation_lower_bound` |
| Definition 6.1 (`PMR`, `main.tex:562`) | `PMRInstance`, `PMRInstance.IsPerfectMatching`, `PMRInstance.PMRStep`, `PMRLang`, `pmr_pspaceComplete` |
| Section 6 reduction (`main.tex:568-661`) | `buildSection5Inst`, `pmrToEF1`, `computableInPolyTime_pmrToEF1`, `section5_no_valid_transfer`, `pmrStep_to_validOperation`, `validOperation_from_matching`, `section5_alternative_ef1_allocation`, `mem_pmrToEF1_iff`, `thm_pspace` |
| Definitions A.1–A.5, Problem A.6 & Remarks A.7–A.8 (`main.tex:685-730`) | `AntitoneValuation`, `ChoreAdditiveValuation`, `ChoresEF1Envies`, `ChoresIsEF1Happy`, `choresEF1EnvyAmount`, `ChoresIsEF1`, `ChoresIsNearEF1`, `ChoresIsValidTransfer`, `ChoresEF1Restorable`, `choresIsEF1_iff_negate`, `choresIsValidTransfer_iff_negate` |
| Algorithm 3 & Lemma A.9 (`algo:EF1_identical_chores`, `lem:ef1_identical_monotone_chores`, `main.tex:735, 771`) | `ef1RestorerChoresRun`, `lem_ef1_identical_monotone_chores`, `choresEF1Restorable_of_identical` |
| Lemma A.10 & Theorem A.11 (`lem:ef1_identical_complexity_chores`, `thm:identical_chores`, `main.tex:805-811`) | `thm_identical_chores`, `ef1RestorerChores_card_le_div_of_uniform`, `ef1RestorerChores_card_le_half_of_additive`, `counterexample_identical_additive_chores_mn_bound` |
| Appendix B.1 Mixed Manna (`sec:ef1_mixed_manna`, `main.tex:823-831`) | `MixedAdditiveValuation`, `MixedIsEF1`, `MixedIsNearEF1`, `mixedMannaAlloc`, `mixedManna_initial_properties`, `mixedManna_no_pointwise_valid_transfer`, `mixedManna_no_transfer_involving_unhappy`, `mixedManna_transfer_reaches_isEF1`, `mixedManna_exchange_reaches_isEF1` |
| Appendix B.2 EFX-Restoration (`sec:efx_restoration`, `main.tex:833-845`) | `EFXEnvies`, `IsNearEFX`, `IsValidEFXTransfer`, `IsValidEFXExchange`, `efxDeadEndAlloc`, `efxDeadEnd_initial_properties`, `efxDeadEnd_no_valid_transfer`, `efxDeadEnd_no_valid_exchange`, `efxLowerBoundAlloc`, `efx_lower_bound_transfers`, `efx_lower_bound_not_restorable_via_valid_transfers` |

## Formalization Notes

During formalization of `arXiv:2410.14421v1` (`main.tex`), four subtle points in the preprint required explicit clarification or sharp repair; each is accompanied by a compiling theorem verified under standard Lean axioms.

1. **Transfer bound `m / n` for general identical additive valuations (Lemma 4.2 / Theorem 3.5, `lem:ef1_identical_complexity` / `thm:identical`, `main.tex:296, 396-410`; chore dual Lemma A.10 / Theorem A.11, `lem:ef1_identical_complexity_chores` / `thm:identical_chores`, `main.tex:805-814`).**
   The counting argument in `main.tex:403-407` treats bundle values as proportional to bundle cardinalities, which holds for identical uniform/binary additive valuations (`w(g) = c > 0` for all `g`, or `0/c`-valued goods) but does not hold for arbitrary non-uniform identical additive weights.
   - **Goods counterexample:** `Papers.arxiv_2410_14421.counterexample_identical_additive_mn_bound` constructs `n = 3` agents and `m = 7` items with identical strictly positive additive weights `(1, 1, 1, 1, 1, 1, 6)` and complete near-EF1 initial allocation `X₀ = ∅`, `X₁ = {0..5}`, `X₂ = {6}`, where Algorithm 1 performs `3 > 7 / 3` transfers and *no* sequence of `≤ 2` single-item transfers reaches any EF1 allocation.
   - **Chores counterexample:** `Papers.arxiv_2410_14421.counterexample_identical_additive_chores_mn_bound` gives the exact negated chore instance with weights `(-1, -1, -1, -1, -1, -1, -6)`.
   - **Sharp repairs:** For identical uniform/binary additive valuations, `Papers.arxiv_2410_14421.ef1Restorer_card_le_div_of_uniform` (and `ef1RestorerChores_card_le_div_of_uniform`) proves Algorithm 1/3 uses at most `m / n` transfers, with tightness proved in `Papers.arxiv_2410_14421.identical_unit_lower_bound` (matching Lemma 4.2 / Footnote 1, `main.tex:396-407`). For arbitrary identical additive valuations, `Papers.arxiv_2410_14421.ef1Restorer_card_le_half_of_additive` (and `ef1RestorerChores_card_le_half_of_additive`) proves the sharp general bound of at most `m / 2` transfers (`≤ 3` on the `m = 7` witness above).

2. **Mixed-manna dead-end example (Appendix B.1, `sec:ef1_mixed_manna`, `main.tex:825-831`).**
   On the `n = 4`-agent, `m = 17`-item mixed-manna instance (`mixedMannaAlloc`, with 1-indexed agents `1..4` in `main.tex` represented as `0..3 : Fin 4` in Lean), `Papers.arxiv_2410_14421.mixedManna_no_pointwise_valid_transfer` confirms that no single-item transfer preserves near-EF1 while maintaining pointwise envy-monotonicity for the unhappy agent (`0`), and `Papers.arxiv_2410_14421.mixedManna_no_transfer_involving_unhappy` confirms that no near-EF1-preserving transfer involving agent `0` avoids increasing her maximum EF1-envy. Without pointwise envy-monotonicity on transfers, transferring a `-1` chore (`g₁₁`) from agent `3` to agent `2` (`Papers.arxiv_2410_14421.mixedManna_transfer_reaches_isEF1`) reaches `MixedIsEF1` in one step; likewise, exchanging `g₁` (`+3`) and `g₃` (`+10`) between agents `1` and `2` (`Papers.arxiv_2410_14421.mixedManna_exchange_reaches_isEF1`) reaches `MixedIsEF1` in one step while strictly decreasing `mixedEF1EnvyAmount` toward every other agent.

3. **EFX-restoration dead-end example (Appendix B.2, `sec:efx_restoration`, `main.tex:837-847`).**
   On the `n = 2`-agent, `m = 6`-good instance (`efxDeadEndAlloc`), `Papers.arxiv_2410_14421.efxDeadEnd_no_valid_transfer` and `Papers.arxiv_2410_14421.efxDeadEnd_no_valid_exchange` verify that no valid EFX transfer or exchange preserving near-EFX and pointwise EFX-envy monotonicity exists (transferring a value-`1` good from agent `1` to agent `2` stays near-EFX because agent `2` remains EFX-happy, but increases agent `1`'s EFX-envy toward agent `2`). The parameterized lower-bound family is formalized in `Papers.arxiv_2410_14421.efx_lower_bound_transfers` (`(n - 1) * (m - n) + 1 ≤ n * k`) and `Papers.arxiv_2410_14421.efx_lower_bound_not_restorable_via_valid_transfers` (for `m ≥ n + 2`).

4. **Section 6 PSPACE-completeness (Theorem 3.7): operation set and unique EF1 allocation (`main.tex:198, 310-315, 549-661`).**
   - **Transfers + exchanges vs. transfers only:** From any non-target matching allocation of the Section 6 reduction `buildSection5Inst I`, `Papers.arxiv_2410_14421.section5_no_valid_transfer` proves that no single-item transfer preserves near-EF1, so Section 6's `PMR` reduction uses exchanges and establishes `Papers.arxiv_2410_14421.thm_pspace : PSPACEComplete encMonotoneBinaryInstance EF1RestorationExchangeLang` (matching the operation set stated at `main.tex:198, 558, 645-656`). To cover Problem 3.4's transfers-only formulation with pointwise envy-monotonicity (`main.tex:278-286, 311`) with equal unconditional rigor, we additionally prove `Papers.arxiv_2410_14421.thm_pspace_transfers : PSPACEComplete encMonotoneBinaryInstance EF1RestorationLang` via a direct polynomial-time reduction from `Cslib.Complexity.NCL.AndOrNCLEdge`.
   - **Unique *reachable* EF1 allocation (`main.tex:643`):** The proof at `main.tex:643` refers to the target matching allocation `Z` as the unique EF1 allocation of the reduced instance. In fact, `Papers.arxiv_2410_14421.section5_alternative_ef1_allocation` exhibits a valid `n = 2` `PMR` instance (`sec5CounterexPMR`) whose Section 6 fair-division instance admits a second complete envy-free (hence EF1) allocation `W` with `W₀ ≠ ∅` (`W ≠ Z`). This does not affect the reduction's soundness: `Papers.arxiv_2410_14421.validOperation_from_matching` and `Papers.arxiv_2410_14421.matchingAlloc_isEF1_iff` prove that `Z` is indeed the unique *reachable* EF1 allocation from the initial allocation.
