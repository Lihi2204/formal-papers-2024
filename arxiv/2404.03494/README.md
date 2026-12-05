# A Topological Reading of Inductive and Coinductive Definitions in Dependent Type Theory

## Formalization Notes

Source: Pietro Sabelli, *A topological reading of inductive and coinductive definitions in Dependent Type Theory*, `arXiv:2404.03494` (`main.tex`).

### 1. Cotransitivity Axiom in `Definition 4` (`main.tex`, line 485)

- **Source location**: Section 3.3, `Definition 4` (Basic topology), `main.tex`, line 485.
- **Note**: Cotransitivity of the positivity relation $a \ltimes U$ is printed with the implication reversed in the universal premise:
  $$a \ltimes U \wedge (\forall x \in A)(x \ltimes V \Rightarrow x \in U) \Rightarrow a \ltimes V.$$
  Under this printed premise, choosing $U = A$ makes $(\forall x \in A)(x \ltimes V \Rightarrow x \in A)$ hold tautologically for every $V \subseteq A$, which would force $a \ltimes V$ for every $V$ (including $V = \emptyset$, contradicting coreflexivity $a \ltimes \emptyset \Rightarrow a \in \emptyset$).
- **Counterexample**: Formalized in `Papers.arxiv_2404_03494.printed_pos_cotrans_counterexample` (`Papers/arxiv_2404_03494/FormalTopology.lean`) on the carrier `Unit` with the empty axiom set, `U = Set.univ`, and `V = ∅`, showing `() ∈ R.ePosRel Set.univ` and `∀ x : Unit, x ∈ R.ePosRel ∅ → x ∈ Set.univ`, while `() ∉ R.ePosRel ∅`.
- **Formalized statement**: Using the standard formal-topology cotransitivity premise $(\forall x \in A)(x \ltimes U \Rightarrow x \in V)$ (`BasicTopology.pos_cotrans` in `Papers/arxiv_2404_03494/FormalTopology.lean`), the coinductively generated positivity relation `R.ePosRel` satisfies cotransitivity (`RuleSet.ePosRel_cotrans`).

### 2. Compatibility Axiom in `Definition 4` (`main.tex`, line 487)

- **Source location**: Section 3.3, `Definition 4` (Basic topology), `main.tex`, line 487.
- **Note**: Compatibility between positivity and basic cover is printed as
  $$a \ltimes V \wedge a \vartriangleleft U \Rightarrow (\exists x \in V)(x \ltimes U),$$
  requiring a witness $x \in V$ that is not merely in $U$ ($V \between U$, i.e., $\exists x \in V, x \in U$) but positive with respect to $U$ ($x \ltimes U$). Even on a generated basic topology `R.generatedBasicTopology`, an element $x \in V \cap U$ can satisfy $x \vartriangleleft U$ by reflexivity without having an infinite branch staying inside $U$.
- **Counterexample**: Formalized in `Papers.arxiv_2404_03494.printed_compat_counterexample` (`Papers/arxiv_2404_03494/FormalTopology.lean`) on the carrier `Bool` with the two-state alternating axiom set (`false ↔ true`), `V = Set.univ`, and `U = {false}`, showing `false ∈ R.ePosRel Set.univ` and `false ∈ R.eCov {false}`, while `¬ ∃ x ∈ Set.univ, x ∈ R.ePosRel {false}` (since any positive element of `{false}` must be `false`, whose transition leads to `true ∉ {false}`).
- **Formalized statement**: Replacing $x \ltimes U$ by $x \in U$ in the conclusion (`BasicTopology.compat`: `pos a V → cov a U → ∃ x ∈ V, x ∈ U` in `Papers/arxiv_2404_03494/FormalTopology.lean`), every axiom set generates a valid basic topology (`RuleSet.generatedBasicTopology` via `RuleSet.ePosRel_compat`).

## Source & Attribution

- **Title**: *A topological reading of inductive and coinductive definitions in Dependent Type Theory*
- **Author(s)**: Pietro Sabelli
- **Copyright**: Copyright © 2024 Pietro Sabelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03494 (`arXiv:2404.03494`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This repository provides a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Pietro Sabelli's preprint *A topological reading of inductive and coinductive definitions in Dependent Type Theory* (`arXiv:2404.03494`), covering every formalizable definition, lemma, proposition, theorem, corollary, and example in Sections 2–5 of `main.tex`:

- **Section 2 (`Compatibility.lean`)**: Encoding of the natural numbers $\mathbb{N}$ via lists of unit (`natEquivListUnit`).
- **Section 3.1 (`ExtensionalMF.lean`)**: Rule/axiom sets (`RuleSet`), derivability (`derSet`) and confutability (`confSet`) operators, closed and consistent predicates, extensional inductive and coinductive predicates (`RuleSet.eInd`, `RuleSet.eCoInd`), Knaster–Tarski fixed-point characterizations (`eInd_eq_lfp`, `eCoInd_eq_sUnion_isConsistent`), classical complement duality and impredicative encodings (`Remark 1`, `compl_eInd`, `compl_eCoInd`, `eInd_eq_sInter_isClosed`), and externalized rule characterizations (`Lemma 1`, `isClosed_iff_external`, `isConsistent_iff_external`).
- **Section 3.2 & Section 4.2 (`IntensionalMF.lean`)**: Proof-relevant rule sets (`PRuleSet`), inductive predicates (`PInd`) with definitional computation rule (`PInd.el_ind`), coinductive predicates (`PCoInd`) constructed via `PFunctor.M` with bisimulation (`PCoInd.bisim`), and impredicative Calculus of Constructions encodings (`Proposition 1`, `ccInd`, `ccCoInd`, `ccInd_iff_nonempty_pInd`, `ccCoInd_iff_nonempty_pCoInd`).
- **Section 3.3 (`FormalTopology.lean`)**: Basic topologies (`BasicTopology`), inductively generated basic covers (`RuleSet.eCov`), coinductively generated positivity relations (`RuleSet.ePosRel`) and positivity predicates (`RuleSet.ePosPred`), the Baire space basic topology and spread characterization (`Example 1`, `baireBasicTopology`, `mem_baire_ePosRel_iff_exists_spread`), externalized topological rules (`Lemma 2`, `eCov_eq_sInter_external`, `ePosRel_eq_sUnion_external`), proof-relevant covers (`PIndCov`) and positivity relations (`PCoIndPos`), and mutual encodability in both levels of the Minimalist Foundation (`Theorem 1`, `RuleSet.eInd_eq_eCov_empty`, `RuleSet.eCoInd_eq_ePosPred`, `RuleSet.eCov_eq_eInd_withReflexivity`, `RuleSet.mem_ePosRel_iff_mem_eCoInd_restrict`, `pIndEquivPIndCovEmpty`, `pCoIndEquivPCoIndPosUnit`, `pIndCovEquivPIndWithReflexivity`, `pCoIndPosEquivSigmaPCoInd`).
- **Section 4 (`MLTTContainers.lean`)**: Indexed containers (`IndexedContainer`) over `PaperLib.Logic.SetoidWType.DependentWType.DWType`, mutual encodability in Martin-Löf type theory of W-types, dependent W-types, proof-relevant inductive predicates, and proof-relevant inductive basic covers (`Theorem 2`, `IndexedContainer.dwEquivSigmaLegalW`, `pIndEquivDW`, `wTypeEquivPIndCovEmpty`), dependent polynomial and copolynomial endofunctors with slice-category decompositions (`indexedContainer_slice_derFunctor_equiv`, `indexedContainer_slice_confFunctor_equiv`), `Lemma 3` (`derFunctorEquivIndexed`, `indexedDerFunctorEquivRuleSet`), `Lemma 4` (`confFunctorEquivIndexed`, `indexedConfFunctorEquivRuleSet`), `Proposition 2` (`confFunctorEquivDerFunctor`), dependent M-types constructed via `PFunctor.M` (`IndexedContainer.DM`), and `Corollary 1` (`DerGfpModel`, `dependentM_encodes_pCoInd`).
- **Section 5 (`Compatibility.lean`)**: All seven foundational compatibility results of `Corollary 2` across $\mathbf{MLTT_0} + \mathsf{W}$, $\mathbf{HoTT}$ (h-propositions), $\mathbf{MLTT_0} + \mathsf{W} + \mathsf{funext} + \mathsf{K}$, $\mathbf{CIC}$, $\mathcal{T}_{\mathbf{Topos}}$, and $\mathbf{CZF}$ (including Aczel's `PSet` instantiation `eMF_cind_compatible_CZF_PSet`), plus non-vacuity witnesses on $\mathbb{N}$ (`evenRuleSet`).

Two minor typographical slips in `Definition 4` of the source preprint (lines 485 and 487 of `main.tex`) are documented with counterexamples and standard formal-topology repairs in `## Formalization Notes`.

## Module Organization

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2404_03494` (`Papers/arxiv_2404_03494.lean`) | Sections 2–5 (Umbrella) | Re-exports all five modules below |
| `Papers.arxiv_2404_03494.ExtensionalMF` | Section 3.1 | `RuleSet`, `RuleSet.eInd`, `RuleSet.eCoInd`, `RuleSet.compl_eInd`, `RuleSet.eInd_eq_sInter_isClosed`, `RuleSet.isClosed_iff_external`, `RuleSet.isConsistent_iff_external` |
| `Papers.arxiv_2404_03494.IntensionalMF` | Sections 3.2, 4.2 (`Proposition 1`) | `PRuleSet`, `PInd`, `PCoInd`, `PCoInd.bisim`, `ccInd`, `ccCoInd`, `ccInd_iff_nonempty_pInd`, `ccCoInd_iff_nonempty_pCoInd` |
| `Papers.arxiv_2404_03494.FormalTopology` | Section 3.3 (`Definition 4`, `Example 1`, `Lemma 2`, `Theorem 1`) | `BasicTopology`, `RuleSet.generatedBasicTopology`, `mem_baire_ePosRel_iff_exists_spread`, `PIndCov`, `PCoIndPos`, `pIndEquivPIndCovEmpty`, `pCoIndEquivPCoIndPosUnit`, `pIndCovEquivPIndWithReflexivity` |
| `Papers.arxiv_2404_03494.MLTTContainers` | Section 4 (`Theorem 2`, `Lemmas 3–4`, `Proposition 2`, `Corollary 1`) | `IndexedContainer`, `IndexedContainer.dwEquivSigmaLegalW`, `pIndEquivDW`, `wTypeEquivPIndCovEmpty`, `derFunctorEquivIndexed`, `confFunctorEquivIndexed`, `confFunctorEquivDerFunctor`, `IndexedContainer.DM`, `dependentM_encodes_pCoInd` |
| `Papers.arxiv_2404_03494.Compatibility` | Sections 2, 5 (`Corollary 2`) | `natEquivListUnit`, `iMF_ind_compatible_MLTT_W`, `iMF_ind_compatible_HoTT`, `iMF_cind_compatible_MLTT_W_funext_K`, `iMF_cind_compatible_CIC`, `eMF_cind_compatible_Topos`, `eMF_cind_compatible_CZF_PSet` |
