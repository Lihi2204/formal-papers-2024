# Computationally Bounded Robust Compilation and Universally Composable Security

Lean 4 formalization of the abstract framework and all definitions, axioms, lemmas, propositions,
and theorems in Sections 2–5 of Künnemann, Patrignani, and Cecchetti (`arXiv:2401.15041`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *Computationally Bounded Robust Compilation and Universally Composable Security*
- **Author(s)**: Robert Künnemann, Marco Patrignani, Ethan Cecchetti
- **Copyright**: Copyright © 2024 Robert Künnemann, Marco Patrignani, Ethan Cecchetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15041 (`arXiv:2401.15041v1`); DOI: https://doi.org/10.1109/CSF61375.2024.00024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers **all 21 formal mathematical items** in Sections 2–5 of `main.tex`
(8 definitions, 4 semantic axioms packaged as a structure/predicates with concrete inhabitants,
4 lemmas, 2 propositions, and 3 main theorems), together with the inline definitions and
instantiations (`Behav`, `CH`, `Hyp`, `HypCls`, `Emul`, statistical UC via `≅`, and
non-symmetric behavioral refinement via `⊆`), all proved under standard Lean axioms.

Section 6 of the paper presents an external CryptoVerif mechanization of the WireGuard record
subprotocol (~200 lines of CryptoVerif code external to `main.tex`, summarized by three oracle
excerpts and a 7-step script description); that external tool case study is outside the Lean 4
theorem scope of this package.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2401_15041` and are exported via
`Papers/arxiv_2401_15041.lean`:

| Module | Contents |
| :--- | :--- |
| `Indistinguishability.lean` | Definition 2 (`EnsembleIndist`), exact equivalence to `Cslib.Crypto.Negligible` over `Cslib.Crypto.Game` (`PMF Bool`) and `Cslib.Crypto.Game.Indistinguishable`, and extended-real indistinguishability `WeightIndist`. |
| `RobustCompilation.lean` | `TraceSemantics`, `RHC` (Definition 4), `PRHC` (Definition 7), `PRHP` (Definition 8), `hypEq`, `hypEqCls`, `emulSet`, Proposition 1, Lemmas 1, 3, and 4, Theorem 3 (`prhc_iff_prhp_hypEqCls`, requiring only reflexivity and transitivity), `RHC ↔ PRHP Set.univ True True`, behavioral refinement (`⊆`), and sequential `PRHC` composition. |
| `ComputationalRC.lean` | `ParamTrace`, `behavAt`, `traceBitWeight`, `compInd` / `progCompInd` (Definition 5), `statInd` (`≅`), `CRHC` (Definition 6), `compHyperOf`, `compHyper`, Proposition 2, Theorem 1 (`crhc_iff_prhp_compHyper`, `crhc_iff_forall_compHyper`), and statistical hyperproperty preservation. |
| `UCConnection.lean` | `PerfUC` (Definition 1), `CompUC` (Definition 3), `StatUC`, `UCRCSemantics` (Axioms 1, 2, 4), `NonProbEnvCompleteComp` (Axiom 3) and its perfect/statistical counterparts, `CanonEnvHalts`, the trace-weight semantic bridge (`traceBitWeight_behavT_eq_execT`, `traceBitWeight_behavS_eq_execS`), Lemma 2 (`compUC_iff_mem_emulSet`, `perfUC_iff_mem_emulSet_eq`, `statUC_iff_mem_emulSet`), Theorem 2 (`crhc_iff_forall_compUC`), and the recovered perfect and statistical UC–RC correspondences. |
| `Witnesses.lean` | Concrete interactive commitment/leakage protocol model (`protoBridge`) inhabiting `UCRCSemantics`, all Axiom 3 variants, and `CanonEnvHalts` (`protoBridge_joint_nonvacuous`), plus strict separations of `CompUC` from `PerfUC` and `StatUC`, `CRHC` from `RHC` (`protoCompiler_crhc_and_not_rhc`), and `PRHC (· ⊆ ·)` from `PRHC Eq`. |

## Statement Correspondence (`main.tex`)

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2401_15041.*`) |
| :--- | :--- |
| Definition 1 (`def:perf-uc`, L426–430) | `PerfUC` |
| Definition 2 (`def:indist`, L444–450) | `EnsembleIndist`, `ensembleIndist_iff_negligible` |
| Definition 3 (`def:comp-uc`, L457–461) | `CompUC`, `compUC_iff_gameIndistinguishable` |
| Definition 4 (`def:rhc`, L481–486) | `RHC`, `rhc_iff_behav_eq`, `rhc_iff_prhp_univ` |
| Behavior definitions (L553–557) | `TraceSemantics.behav`, `behavAt`, `traceBitWeight` |
| Definition 5 (`def:prgm-comp-ind`, L566–572) | `compInd`, `progCompInd` |
| Definition 6 (`defn:comprhc`, L598–603) | `CRHC` |
| Hyperproperties `CH(F)`, `CH` (L656–669) | `compHyperOf`, `compHyper` |
| Theorem 1 (`thm:comprhc-ch`, L671–679) | `crhc_iff_prhp_compHyper`, `crhc_iff_forall_compHyper` |
| Axiom 1 (`ax:uc-rc`, L702–707) | `UCRCSemantics.ax_uc_rc_trg`, `UCRCSemantics.ax_uc_rc_src` |
| Axiom 2 (`ax:canon-env`, L711–716) | `UCRCSemantics.ax_canon_env_trg`, `UCRCSemantics.ax_canon_env_src` |
| Axiom 3 (`ax:nonprob-complete`, L722–726) | `UCRCSemantics.NonProbEnvCompleteComp` (and `NonProbEnvCompletePerf`, `NonProbEnvCompleteStat`) |
| Axiom 4 (`ax:final-bit`, L738–743) | `UCRCSemantics.ax_final_bit_trg`, `UCRCSemantics.ax_final_bit_src` |
| Theorem 2 (`thm:compRHCeqUC`, L746–749) | `UCRCSemantics.crhc_iff_forall_compUC` |
| Definition 7 (`def:pred-rhc`, L781–790) | `PRHC` |
| Proposition 1 (unlabeled, L799–807) | `prhc_eq_true_iff_rhc` |
| Proposition 2 (`prop:comprhc-is-predrhc`, L814–816) | `prhc_compInd_iff_crhc` |
| Definition 8 (`def:pred-rhpx`, L825–833) | `PRHP` |
| `Hyp_{≡,Q}(F)`, `HypCls_{≡,Q}` (L854–860) | `hypEq`, `hypEqCls` |
| Theorem 3 (`thm:predrhc-is-predrhpx`, L866–874) | `prhc_iff_prhp_hypEqCls` |
| Statistical UC & `≅` (§4.1, L906–914) | `statInd`, `StatUC`, `UCRCSemantics.statUC_iff_mem_emulSet`, `UCRCSemantics.prhc_statInd_iff_forall_statUC` |
| Behavioral refinement `⊆` (§4.1, L992–994) | `prhc_subset_iff_prhp_hypEqCls`, `prhc_subset_strictly_weaker_than_eq` |
| Emulation set `Emul` (L1011–1016) | `emulSet` |
| Lemma 1 (`lem:emul-is-rhc`, L1023–1025) | `prhc_iff_forall_mem_emulSet` |
| Lemma 2 (`lem:emul-is-uc`, L1029–1034) | `UCRCSemantics.compUC_iff_mem_emulSet`, `UCRCSemantics.perfUC_iff_mem_emulSet_eq` |
| Lemma 3 (`lem:emul-is-rhp`, L1051–1058) | `prhp_hypEqCls_iff_emulSet_subset` |
| Lemma 4 (`lem:emul-in-eq-contain`, L1061–1067) | `mem_emulSet_iff_emulSet_subset` |

## Modeling Choices

- **Canonical probability and negligibility carriers**: Binary execution distributions use
  `Cslib.Crypto.Game` (`PMF Bool`), finite trace distributions use `PMF (List Act)`, and
  indistinguishability (`EnsembleIndist`) is proved equivalent to `Cslib.Crypto.Negligible` of
  `Cslib.Crypto.Game.advantage` (`ensembleIndist_iff_negligible`) and to
  `Cslib.Crypto.Game.Indistinguishable` (`forall_ensembleIndist_iff_gameIndistinguishable`).
- **Explicit non-probabilistic environment restriction (`isNonProb Z`)**: In `compInd`,
  `compHyperOf`, and `statInd`, trace-set indistinguishability explicitly restricts the quantified
  environment `Z` to deterministic (non-probabilistic) environments (`isNonProb Z`, alongside
  `isPPT Z` in `compInd` and `compHyperOf`). Making deterministic environments explicit in the
  restricted-behavior semantics `Behav(W)|_Z` (`traceBitWeight`) ensures that Axiom 2
  (`ax_canon_env`, which applies to non-probabilistic environments) directly aligns
  `traceBitWeight` with `Exec`, while `CompUC`, `PerfUC`, and `StatUC` still quantify over all
  (including probabilistic) environments and are bridged to `CRHC` and `emulSet` in Lemma 2 and
  Theorem 2 via Axiom 3 (`NonProbEnvCompleteComp` and its perfect/statistical counterparts).
- **Extended-real trace-set weights (`WeightIndist`)**: Arbitrary trace sets `T : Set (ParamTrace Act)`
  appearing in `CH` and `HypCls` need not sum to a finite probability; defining `traceBitWeight`
  in `ℝ≥0∞` and comparing via `ennDiff` ensures `compInd` and `statInd` are genuine equivalence
  relations on all of `Set (ParamTrace Act)` with zero `⊤.toReal = 0` totalization artifacts,
  while agreeing identically with `EnsembleIndist` on `PMF Bool` outputs (`weightIndist_of_game_iff`).
- **Minimal hypotheses per theorem**: Axioms 1, 2, and 4 are bundled in `UCRCSemantics` and
  Axiom 3 (`NonProbEnvCompleteComp`) is passed explicitly, sufficing without extra assumptions for
  Lemma 2 (computational) and Theorem 2 (`crhc_iff_forall_compUC`). The prose halting property of
  the canonical environment `z(m)` (`main.tex:699-700`, stating that `z(m)` halts with final bit
  `1`) is isolated as `CanonEnvHalts` and relaxed from final bit `1` to halting with some final
  bit (`∃ b : Bool`), which is strictly weaker and suffices for the forward direction of the
  perfect UC half of Lemma 2 (`perfUC_iff_mem_emulSet_eq`). All axioms and properties are jointly
  witnessed on a concrete interactive protocol model in `Witnesses.lean`
  (`protoBridge_joint_nonvacuous`).
