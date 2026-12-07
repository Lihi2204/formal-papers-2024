# Proving Cutoff Bounds for Safety Properties in First-Order Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Raz Lotan, Eden Frenkel, and Sharon Shoham,
*Proving Cutoff Bounds for Safety Properties in First-Order Logic* (`arXiv:2408.10685`).

## Source & Attribution

- **Title**: *Proving Cutoff Bounds for Safety Properties in First-Order Logic*
- **Author(s)**: Raz Lotan, Eden Frenkel, Sharon Shoham
- **Copyright**: Copyright © 2024 Raz Lotan, Eden Frenkel, Sharon Shoham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10685 (`arXiv:2408.10685v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2408_10685` and are re-exported by
`Papers/arxiv_2408_10685.lean`:

- `Papers/arxiv_2408_10685/Defs.lean` — Transition systems (`TransitionSystem`, bridged to
  `Cslib.LTS` via `TransitionSystem.toLTS` and `reachable_iff_canReach`), traces, reachability,
  safety, inductive invariants, first-order structures (`FOState`), substructures (`IsSubstructure`),
  validity, first-order specifications (`FOSpec`) inducing $T_{\mathcal{D}}$, $T_{\mathrm{fol}}$,
  and $T_{\mathrm{fin}}$, cardinality formulas (`sizeLe`, `realize_sizeGt_iff` via
  `Cslib.Logic.FO.realize_cardGe_iff_le_card`), and Footnote 1 universe independence
  (`isSafe_finTS_iff_all_finite_types`).
- `Papers/arxiv_2408_10685/Cutoff.lean` — Cutoffs (Definition 1, `IsCutoff`, `exists_cutoff`),
  size-reducing simulations (Definition 2, `IsSizeReducingSimulation`), soundness of size-reducing
  simulations (Theorem 1, `isCutoff_of_isSizeReducingSimulation`), strong size-reducing simulations
  (Definition 3, `IsStrongSizeReducingSimulation`), soundness of strong size-reducing simulations
  (Lemma 1, `IsStrongSizeReducingSimulation.toSizeReducingSimulation`), and separation showing the
  converse of Lemma 1 fails (`exists_sizeReducingSim_no_strongSim`).
- `Papers/arxiv_2408_10685/Encoding.lean` — First-order definable size-reducing relations $H_\eta$
  (Definition 4, `sizeReducingRel`, `finSizeReducingRel`), strict size reduction (Lemma 2,
  `card_lt_of_sizeReducingRel`), $z$-excluded formulas (Definition 5, `excludeBoundedFormula`,
  `excludeSentence`) and the domain extension lemma (Lemma 3, `realize_excludeBoundedFormula`,
  `realize_excludeSentence`), identity/stutter and closure formulas (`idSentence`, `closureFormula`),
  the four-copy language `QuadLang`, all seven verification conditions of Figure 1 (`vcIota`,
  `vcTau`, `vcSafety`, `vcProject`, `vcGamma`, `vcMuInit`, `vcMuConsec`, bundled in `SimulationVCs`,
  `TotalityVCs`, `AllVCs`), high-low updates (Definition 6, `HighLowUpdate`), totality (Lemma 5,
  `HighLowUpdate.exists_low_interp`), simulation validation (Lemma 4, `vc_simulation`), inductive
  totality (Lemma 6, `vc_inductive_totality`, `vc_inductive_totality_of_constants`), overall
  soundness (Theorem 2, `summary`, `summary_of_constants`), conjoining invariants (Remark 1,
  `conjoinInvariant_inductive`), and hint soundness (Section 5.1, `hint_soundness`).
- `Papers/arxiv_2408_10685/Examples.lean` — Counterexamples at $k = 0$ on a nonempty constant-free
  vocabulary (`vc_inductive_totality_counterexample_zero`, `summary_counterexample_zero`), and full
  formalization of Example 1 (`TreeTermination`, `treeSpec`, `treeSafety`, `treeUniversalSafety`,
  `treeUpdate`, `treeTermination_allVCs`, `treeTermination_strong_simulation_and_cutoff`,
  `treeTermination_safe_le_two`, `treeTermination_safe_fin`, `treeTermination_universal_safe_fin`,
  `treeTermination_not_safe_fol`, and `exists_safe_fin_not_safe_fol`).

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2408_10685.*`) |
| --- | --- |
| §2 Transition systems, traces, safety, inductive invariants (`main.tex:272-286`) | `TransitionSystem`, `TransitionSystem.IsTrace`, `TransitionSystem.Reachable`, `TransitionSystem.IsSafe`, `TransitionSystem.IsInductiveInvariant`, `TransitionSystem.isSafe_of_inductiveInvariant` |
| §2 FO structures, substructures, validity (`main.tex:289-321`) | `FOState`, `FOState.IsSubstructure`, `IsValid`, `IsValidSentence`, `FOSpec.isSafe_finTS_iff_all_finite_types` |
| §3.1 $T_{\mathcal{D}}$, $T_{\mathrm{fol}}$, $T_{\mathrm{fin}}$, $\mathrm{size}_{\le k}$, $T_{\mathrm{fol}} \models P \Rightarrow T_{\mathrm{fin}} \models P$ (`main.tex:327-387`) | `FOSpec`, `FOSpec.domainTS`, `FOSpec.folTS`, `FOSpec.finTS`, `FOSpec.sizeLe`, `FOSpec.isSafe_finTS_of_isSafe_folTS`, `exists_safe_fin_not_safe_fol` |
| Example 1 `TreeTermination` (`ex1`, `main.tex:389-420, 789-820`) | `treeLang`, `treeSpec`, `treeSafety`, `treeUniversalSafety`, `treeUpdate`, `treeTermination_allVCs`, `treeTermination_strong_simulation_and_cutoff`, `treeTermination_safe_fin`, `treeTermination_universal_safe_fin`, `treeTermination_not_safe_fol` |
| Definition 1 (`def:cutoff`, `main.tex:431-443`) | `IsCutoff`, `isCutoff_iff_encard`, `exists_cutoff` |
| Definition 2 (`def:size_reducing_sim`, `main.tex:454-463`) | `IsSizeReducingSimulation` |
| Theorem 1 (`theorem:soundness`, `main.tex:470-472, 1038-1052`) | `isCutoff_of_isSizeReducingSimulation` |
| Definition 3 (`def:strong_size_reducing_sim`, `main.tex:498-513`) | `IsStrongSizeReducingSimulation` |
| Lemma 1 (`lem:strong_is_weak`, `main.tex:519-525, 1055-1065`) | `IsStrongSizeReducingSimulation.toSizeReducingSimulation`, `isCutoff_of_isStrongSizeReducingSimulation`, `exists_sizeReducingSim_no_strongSim` |
| Definition 4 (`def: relation_from_sq`, `main.tex:571-580`) | `IsEtaSubstructure`, `sizeReducingRel`, `finSizeReducingRel` |
| Lemma 2 (`lem:size_reduction`, `main.tex:588-590, 1067-1072`) | `card_lt_of_sizeReducingRel` |
| Definition 5 (`main.tex:603-612`) | `excludeBoundedFormula`, `excludeFormula`, `excludeSentence` |
| Lemma 3 (`lem:domain_extension`, `main.tex:620-626, 1079-1122`) | `realize_excludeBoundedFormula`, `realize_excludeSentence` |
| Figure 1 VCs (1)–(7) (`fig:verificationsconditions`, `main.tex:675-705`) | `vcIota`, `vcTau`, `vcSafety`, `vcProject`, `vcGamma`, `vcMuInit`, `vcMuConsec`, `SimulationVCs`, `TotalityVCs`, `AllVCs` |
| Lemma 4 (`lem:vc_simulation`, `main.tex:667-670, 1128-1151`) | `vc_strong_initiation`, `vc_strong_simulation`, `vc_fault_preservation`, `vc_simulation` |
| Definition 6 (`def:mu-update`, `main.tex:714-721`) | `HighLowUpdate`, `HighLowUpdate.formula`, `HighLowUpdate.realize_formula_iff` |
| Lemma 5 (`lem:totality`, `main.tex:732-734, 1153-1163`) | `HighLowUpdate.exists_low_interp` |
| Lemma 6 (`lem:vc_inductive_totality`, `main.tex:761-765, 1166-1181`) | `vc_totality_step`, `vc_inductive_totality` (`1 ≤ k`), `vc_inductive_totality_of_constants` (`Nonempty L.Constants`), `vc_inductive_totality_counterexample_zero` |
| Remark 1 (`remark:invariants`, `main.tex:768-770`) | `HighLowUpdate.conjoinInvariant`, `conjoinInvariant_inductive` |
| Theorem 2 (`theo:summary`, `main.tex:779-783, 1184-1191`) | `summary` (`1 ≤ k`), `summary_of_constants` (`Nonempty L.Constants`), `summary_counterexample_zero` |
| §5.1 Hint soundness (`main.tex:865-872`) | `hint_soundness` |

## Upstream Libraries Reused

- **Mathlib**: `FirstOrder.Language`, `FirstOrder.Language.Structure`, `FirstOrder.Language.Term`,
  `FirstOrder.Language.BoundedFormula`, `FirstOrder.Language.Formula`,
  `FirstOrder.Language.Sentence`, `FirstOrder.Language.Substructure`,
  `FirstOrder.Language.ClosedUnder`, `FirstOrder.Language.LHom`,
  `FirstOrder.Language.sumStructure`, `FirstOrder.Language.Sentence.cardGe`,
  `FirstOrder.Language.StrongHomClass.realize_formula`, `Relation.ReflTransGen`, `Set.ncard`,
  `Set.encard`.
- **Cslib**: `Cslib.LTS`, `Cslib.LTS.CanReach` (bridged to `TransitionSystem` via
  `TransitionSystem.toLTS` and `TransitionSystem.reachable_iff_canReach`).
- **CslibFrontier**: `Cslib.Logic.FO.realize_cardGe_iff_le_card` (reused in
  `FOSpec.realize_sizeGt_iff`).

## Formalization Notes

- **Boundary condition $k = 0$ in Lemma 6 (`lem:vc_inductive_totality`, `main.tex:761-765`,
  appendix `main.tex:1166-1181`) and Theorem 2 (`theo:summary`, `main.tex:779-783`, appendix
  `main.tex:1184-1191`) of `arXiv:2408.10685`**: Section 2 (`main.tex:303`) defines first-order
  structures over nonempty domains $\mathcal{D} \neq \emptyset$. Both Lemma 6 and Theorem 2 are
  stated for an arbitrary $k \in \mathbb{N}$ without assuming $k \ge 1$ or the presence of a
  constant symbol in $\Sigma$. When $k = 0$ and $\Sigma$ contains no constant symbols, all seven
  verification conditions of Figure 1 can hold while deleting $d_0$ from a 1-element domain
  $\{d_0\}$ produces $\emptyset$, which is not a valid nonempty domain.
  - **Counterexamples**: `Papers.arxiv_2408_10685.vc_inductive_totality_counterexample_zero` and
    `Papers.arxiv_2408_10685.summary_counterexample_zero` exhibit a nonempty constant-free
    relational vocabulary (`unaryRelLang`), specification (`zeroSpec`, `zeroSafety`), and high-low
    update (`zeroUpdate`) for which all seven verification conditions hold at $k = 0$
    (`zeroUpdate_allVCs`), yet inductive totality, strong size-reducing simulation, and the cutoff
    bound $k = 0$ all fail.
  - **Sharp repairs**: Adding the mild side condition `1 ≤ k` (the standard case for cutoffs over
    nonempty domains) suffices for all vocabularies (`vc_inductive_totality`, `summary`).
    Alternatively, when the vocabulary contains at least one constant symbol
    (`Nonempty L.Constants`), VC (4) (`vcProject`) forces the constant's interpretation in
    $\mathcal{I}^\ell$ to be distinct from $d_0$, so $\mathcal{D} \setminus \{d_0\}$ is
    automatically nonempty and both Lemma 6 and Theorem 2 hold unconditionally for every $k \in
    \mathbb{N}$ (`vc_inductive_totality_of_constants`, `summary_of_constants`).
- **Modeling conventions**: Finite conjunctions over all symbols in $\Sigma$ (`idSentence`,
  `closureFormula`, `HighLowUpdate.formula`) carry the standard `[Finite L.Symbols]` typeclass
  assumption implicit in Section 4. The main development follows the paper's single-sorted
  first-order setting of Sections 2–4 (Section 4.5 `subsec:many_sorted` discusses the standard
  many-sorted extension informally, and Section 5.1's hint soundness rule is formalized in
  `hint_soundness`).
