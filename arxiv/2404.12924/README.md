# Partial orders are the free conservative cocompletion of total orders

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `Posets.tex` (*"Partial orders are the free conservative cocompletion of total orders"* by Calin Tataru, `arXiv:2404.12924`, *Theory and Applications of Categories*, 2025, DOI `10.70930/tac/10wg15rg`). Every counterexample and amended statement below is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Simplicial identities (`Posets.tex`, Section 2, lines 137 and 139)

- **Source text**: The list of simplicial identities gives
  $$\sigma_j \delta_i = \delta_j \sigma_{i - 1} \quad (i < j), \qquad \sigma_j \delta_i = \delta_{j - 1} \sigma_i \quad (i > j + 1).$$
- **Note**: In both equations the indices $i$ and $j$ on the right-hand side are transposed (and the expressions $\sigma_{i-1}$ at $i = 0$ and $\delta_{j-1}$ at $j = 0$ would be out of range).
- **Lean counterexamples**:
  - `Papers.arxiv_2404_12924.errata_simplicial_identity_137_counterexample` (`MainTheorem.lean`) verifies in `SimplexCategory` at $n = 3$, $i = 1$, $j = 2$ that $\delta_1 \gg \sigma_2 \neq \sigma_0 \gg \delta_2$ (by `decide`).
  - `Papers.arxiv_2404_12924.errata_simplicial_identity_139_counterexample` (`MainTheorem.lean`) verifies in `SimplexCategory` at $n = 4$, $j = 1$, $i = 3$ that $\delta_3 \gg \sigma_1 \neq \sigma_3 \gg \delta_0$ (by `decide`).
- **Amended statements**: $\sigma_j \delta_i = \delta_i \sigma_{j - 1}$ for $i < j$ (`SimplexCategory.δ_comp_σ_of_le`) and $\sigma_j \delta_i = \delta_{i - 1} \sigma_j$ for $i > j + 1$ (`SimplexCategory.δ_comp_σ_of_gt`).

### 2. Chain set ambient product (`Posets.tex`, line 432)

- **Source text**: Lemma states that $X_n$ is isomorphic to
  $$\{(x_0, \dots, x_n) \in X_0^n \mid x_i \leq_X x_{i + 1}\}.$$
- **Note**: An $n$-simplex has $n + 1$ vertices $(x_0, \dots, x_n)$, so the ambient Cartesian power is $X_0^{n + 1}$ rather than $X_0^n$. At $n = 0$, $X_0^0$ is a singleton while $(N\,\mathrm{Bool})_0$ has two distinct elements.
- **Lean counterexample**: `Papers.arxiv_2404_12924.errata_nerve_chains_432_counterexample` (`MainTheorem.lean`) proves that $N(\mathrm{Bool})$ is a continuous simplicial set for which there is no bijection between $(N\,\mathrm{Bool})_0$ and $\mathrm{Fin}\,0 \to (N\,\mathrm{Bool})_0$.
- **Formalized statement**: `Papers.arxiv_2404_12924.SSetChain X n` (`{ x : Fin (n + 1) → X _⦋0⦌ // ∀ i : Fin n, ssetEdgeRel X (x i.castSucc) (x i.succ) }`) and `Papers.arxiv_2404_12924.ssetSimplexEquivChain` (`ContinuousSimplicialSets.lean`).

### 3. Transitivity colimit/limit diagram (`Posets.tex`, lines 474 and 481)

- **Source text**: In the colimit diagram at `\ord 2` (line 474) and its dual limit diagram at $X_2$ (line 481), the rightmost vertical morphism $\ord 0 \to \ord 1$ (dually $X_1 \to X_0$) is written $\delta_1$ (dually $d_1$).
- **Note**: On the rightmost triangle of the colimit diagram, $\delta_0 \circ \delta_1$ sends $0 \mapsto 1 \in \ord 2$, whereas the adjacent leg $\delta_1 \circ \delta_0$ sends $0 \mapsto 2 \in \ord 2$, so the diagram does not commute as printed. Replacing the rightmost vertical leg with $\delta_0$ (dually $d_0$) makes both paths send $0 \mapsto 2$.
- **Lean counterexample**: `Papers.arxiv_2404_12924.errata_transitivity_diagram_474_counterexample` (`MainTheorem.lean`) verifies $\delta_1 \gg \delta_0 \neq \delta_0 \gg \delta_1$ and $\delta_0 \gg \delta_0 = \delta_0 \gg \delta_1$ in `SimplexCategory` (by `decide`).
- **Formalized statement**: `Papers.arxiv_2404_12924.transDiagram`, `Papers.arxiv_2404_12924.transCocone`, and `Papers.arxiv_2404_12924.isColimitTransCocone` (`SimplexColimitDiagrams.lean`), using $\delta_0$ on the `v12 ≤ e12` leg.

### 4. Degeneracy map vertex tuple indexing (`Posets.tex`, proof of `\label{lma:reflexivity}`, line 579)

- **Source text**: In the pullback argument for $s_i : X_{n + 1} \to X_{n + 2}$, line 579 writes the induced map as
  $$(x_0, \dots, x_{n + 2}) \mapsto (x_1, \dots, x_i, x_i, \dots, x_{n + 2}).$$
- **Note**: The domain $X_{n + 1}$ consists of $(n + 2)$-tuples $(x_0, \dots, x_{n + 1})$ rather than $(n + 3)$-tuples, and the image begins with $x_0$ and ends with $x_{n + 1}$ rather than dropping $x_0$ and starting at $x_1$. (Analogous $(n + 2)$-vs-$(n + 3)$ upper-index shifts appear in the surrounding pullback formulas at lines 505, 523, and 541 of `\label{lma:transitivity}`; the lemma statements at lines 462 and 550 are unaffected.)
- **Lean counterexample**: `Papers.arxiv_2404_12924.errata_reflexivity_map_579_counterexample` (`MainTheorem.lean`) constructs the $1$-simplex $e = (0, 1)$ in the nerve of `Fin 3` ($n = 0$, $i = 0$) and verifies $(s_0 e)_0 = 0 \neq 1 = e_1$.
- **Formalized statement**: `Papers.arxiv_2404_12924.σ_ssetSimplexEquivChain` (`ContinuousSimplicialSets.lean`), giving the exact vertex action $(s_i x)_k = x_{\mathrm{predAbove}\,i\,k}$ for all $n$ and $i : \mathrm{Fin}\,(n + 1)$.

## Source & Attribution

- **Title**: *Partial orders are the free conservative cocompletion of total orders*
- **Author(s)**: Calin Tataru
- **Copyright**: Copyright © 2025 Calin Tataru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12924 (`arXiv:2404.12924v1`); DOI: https://doi.org/10.70930/tac/10wg15rg; Theory and Applications of Categories (Rank #203)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Umbrella Module**: `Papers.arxiv_2404_12924` (`Papers/arxiv_2404_12924.lean`)
- **TeX Source**: `Posets.tex` (`arXiv:2404.12924`)

This formalization covers all definitions, propositions, lemmas, theorems, examples, and corollaries in Sections 1–3 of `Posets.tex` on Mathlib's canonical categories (`SimplexCategory`, `NonemptyFinLinOrd`, `LinOrd`, `PartOrd`, `SSet`). Every theorem is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Paper Structure and Module Map

| Source Section / Label | Key Mathematical Content | Lean Declarations / Modules |
|:--- |:--- |:--- |
| Section 1 (`def:cocompletion`, `prop:cocompletion`) | Free conservative cocompletion definition and Kelly's characterization via continuous presheaves | `CategoryTheory.Limits.IsFreeConservativeCocompletionFor`, `CategoryTheory.Presheaf.ColimitCoconeFamily.isFreeConservativeCocompletionFor_of_eq_isContinuous` (`PaperLib/CategoryTheory/Limits/ConservativeCocompletion.lean`) |
| Section 2 (Orders, `Δ`, `Pos` colimits, Szpilrajn, `prop:dense`, Yoneda example) | Inclusions `Δ ↪ Tos ↪ Pos`, non-cocompleteness and non-initiality of `Δ`, cocompleteness of `Pos`, Szpilrajn order-intersection principle, Ulmer's density theorem, Yoneda density | `Papers/arxiv_2404_12924/Preliminaries.lean` (`Papers.arxiv_2404_12924.yoneda_isDense`), `PaperLib/Order/Category/PosetColimit.lean`, `PaperLib/Order/Extension/OrderIntersection.lean`, `PaperLib/CategoryTheory/Functor/Dense.lean` |
| Section 3, Part 1 (`prop:split-mono`, `prop:delta-cocontinuous`, `prop:delta-dense`) | Split monomorphisms from finite chains, cocontinuity of `Δ ↪ Tos` and `Tos ↪ Pos`, density of `Δ ↪ Pos`, full faithfulness and continuity of `N : Pos ⥤ SSet` | `Papers/arxiv_2404_12924/CocontinuityAndDensity.lean` (`Papers.arxiv_2404_12924.instPreservesColimitsOfSizeSimplexToLinOrd`, `Papers.arxiv_2404_12924.instPreservesColimitsOfSizeLinOrdToPartOrd`, `Papers.arxiv_2404_12924.instPreservesColimitsOfSizeSimplexToPartOrd`, `Papers.arxiv_2404_12924.instIsDenseSimplexToPartOrd`, `Papers.arxiv_2404_12924.partOrdNerveIsoRestrictedYoneda`, `Papers.arxiv_2404_12924.isContinuousOfSize_partOrdNerveFunctor_obj`) |
| Section 3, Part 2 (`lma:relation`, `lma:chains`, `lma:transitivity`, `lma:reflexivity`, `lma:antisymmetry`) | Generating colimit cocones in `Δ`, poset reconstruction `(X₀, ≤_X)` from a continuous simplicial set, Kelly orthogonal-reflection generation, equivalence `Pos ≃ [Δᵒᵖ, Set]_cts` | `Papers/arxiv_2404_12924/SimplexColimitDiagrams.lean` (`Papers.arxiv_2404_12924.simplexColimitCoconeFamily`), `Papers/arxiv_2404_12924/ContinuousSimplicialSets.lean` (`Papers.arxiv_2404_12924.sset_edgeEndpoints_injective_of_isLimitRel`, `Papers.arxiv_2404_12924.ssetSimplexEquivChain`, `Papers.arxiv_2404_12924.posetOfContinuous`, `Papers.arxiv_2404_12924.nervePosetIsoOfIsContinuous`, `Papers.arxiv_2404_12924.simplexColimitCoconeFamily_isContinuous_eq`, `Papers.arxiv_2404_12924.equivalenceContinuousPresheaf`) |
| Main Theorem & Corollary (`Pos` universal property) | `Pos` is the free conservative cocompletion of `Δ` (both skeletal `SimplexCategory` and non-skeletal `NonemptyFinLinOrd`) into any small-cocomplete target category, Left Kan extension colimit formula, and `Bool × Bool` instantiation witness | `Papers/arxiv_2404_12924/MainTheorem.lean` (`Papers.arxiv_2404_12924.isFreeConservativeCocompletionFor_simplexToPartOrd`, `Papers.arxiv_2404_12924.isFreeConservativeCocompletionFor_nonemptyFinLinOrdToPartOrd`, `Papers.arxiv_2404_12924.partOrdCocontinuousExtensionObjIsoColimit`, `Papers.arxiv_2404_12924.partOrdEquivalenceContinuousPresheaf_via_universal_property`) |
