# Generalized Quantifiers Using Team Semantics (`arXiv:2404.17295`)

Lean 4 formalization of Fredrik Engström, *"Generalized quantifiers using team semantics"* (`arXiv:2404.17295`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or `sorry`s.

## Source & Attribution

- **Title**: *Generalized quantifiers using team semantics*
- **Author(s)**: Fredrik Engström
- **Copyright**: Copyright © 2024 Fredrik Engström (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17295 (`arXiv:2404.17295`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Findings

Every definition, lemma, proposition, and theorem in the compiled preprint `quantifiers_by_teams_arxiv.tex` is formalized on canonical `Mathlib.ModelTheory.Semantics` and `PaperLib.Logic.TeamSemantics.FirstOrder` carriers inside `namespace Papers.arxiv_2404_17295`.

Several claims in Sections 2–4 of the preprint fail as literally stated. In particular, maximal team logic (`mt`-logic) and its monotone-increasing quantifier extensions `mt(Q)` satisfy an **Interval Closure Theorem** (`mtModels_interval_closure`, `mtQModels_interval_closure`): for any `L`-automorphism `σ`, if `X ⊨_mt φ` and `X ⊆ U ⊆ X ∪ σ(X)`, then `U ⊨_mt φ`. Consequently, no `mt`-logic formula (and no `mt(Q)` formula with monotone increasing quantifiers `Q`) can express dependence atoms, conditional independence atoms, or general open `ESO`/`D(Q)`/`ESO(Q)` formulas. For every affected statement, this formalization proves both a compiling counterexample on genuine carriers and the corresponding sharp repaired theorem; see [Formalization Notes](#formalization-notes) for the complete item-by-item account.

For the sentence-level direction of `ESO ≤ mt` (Section 2.2) and `ESO(Q) ≤ mt(Q)` (Section 3), the paper's proof via independence/dependence logic does not go through because independence and dependence atoms are not expressible in `mt`-logic; the formalization establishes the upper bounds `mt ≤ ESO`, `mt(Q) ≤ ESO(Q)`, and `D(Q) ≤ ESO(Q)` for both formulas and sentences, together with formula-level impossibility of the converses.

## Module Map

| Module | Paper Section | Key Declarations |
|---|---|---|
| `Papers/arxiv_2404_17295/Teams.lean` | §1.1 | `HasDom`, `DomTeam`, `DomTeam.singletonEmpty_ne_empty`, `DomTeam.teamEx`, `DomTeam.teamAll`, `DomTeam.extendUniv`, `DomTeam.extendFun`, `DomTeam.extendRel`, `DomTeam.relOf`, `DomTeam.toFirstOrderTeam` |
| `Papers/arxiv_2404_17295/FOFormula.lean` | §1.1 | `Atom`, `Literal`, `FOFormula`, `FOFormula.toFormula`, `FOFormula.realize_iff_toFormula`, `FOFormula.denot`, `teamEx_denot`, `teamAll_denot` |
| `Papers/arxiv_2404_17295/DependenceLogic.lean` | §1.1, §2.2 | `DepFormula`, `DepModels`, `DepModels.anti`, `depModels_and_iff`, `depModels_ex_iff`, `depModels_all_iff`, `depModels_iff_restrict_fv`, `depModels_ofFOFormula_iff`, `ModelsCondIndep`, `modelsCondIndep_iff_inter_extendUniv` |
| `Papers/arxiv_2404_17295/MtLogic.lean` | §2.1, §2.2 | `MtFormula`, `MtModels`, `mtModels_ex_iff_extendRel`, `mtModels_all_iff_extendRel`, `mtModels_ofFOFormula_iff`, `mtModels_iff_teamEx_and_teamAll`, `mtModels_all_iff_teamEx`, `exists_teamAllList_eq_teamExList_iff_mtModels_teamExList`, `exists_not_mtModels_allList_iff_teamExList`, `exists_mtModels_of_noExtAnd`, `not_exists_mtModels_extAnd`, `topFormula`, `mtModels_topFormula_iff`, `mtModels_ofFOFormula_and_topFormula_iff` |
| `Papers/arxiv_2404_17295/ExistentialSecondOrder.lean` | §2.1 | `ESOFormula`, `ESOSentence`, `exists_esoFormula_mtModels`, `exists_esoSentence_mtModels` |
| `Papers/arxiv_2404_17295/Expressiveness.lean` | §2.2 | `mtModels_mapEquiv`, `mtModels_interval_closure`, `no_mtFormula_dep_unary`, `no_mtFormula_dep_binary`, `no_mtFormula_condIndep`, `not_eso_le_mt_formulas`, `depTrans`, `depModels_iff_mtModels_depTrans_of_isFirstOrder`, `depModels_iff_mtModels_depTrans_fv_of_isFirstOrder` |
| `Papers/arxiv_2404_17295/GeneralizedQuantifiers.lean` | §3 | `GeneralizedQuantifier`, `GeneralizedQuantifier₂`, `GQ.exists`, `GQ.forall`, `GQ.existsUnique`, `GQ.atMostOne`, `GQ.most`, `GQ.most₂`, `GQ.iter`, `DomTeam.teamGQ`, `FOQFormula`, `MtQFormula`, `DQFormula`, `mtQModels_gq_iff_full`, `mtQModels_ofFOQFormula_iff`, `dqModels_gq_iff_of_not_mem_empty`, `mtQModels_iter_iff` |
| `Papers/arxiv_2404_17295/ESOQLogic.lean` | §3 | `ESOQMatrix`, `ESOQFormula`, `ESOQSentence`, `teamOfRel` |
| `Papers/arxiv_2404_17295/ESOQCombinators.lean` | §3 | `esoQBinOp`, `esoQExtOp`, `esoQQuantPair`, `esoQQuantMem`, `esoQQuantNotMem` |
| `Papers/arxiv_2404_17295/GeneralizedQuantifiersESO.lean` | §3 | `exists_esoQFormula_mtQModels`, `exists_esoQSentence_mtQModels`, `exists_esoQFormula_dqModels`, `exists_esoQSentence_dqModels` |
| `Papers/arxiv_2404_17295/GeneralizedQuantifiersSep.lean` | §3 | `mtQModels_mapEquiv`, `mtQModels_interval_closure`, `no_mtQFormula_dep_unary`, `not_dq_le_mtQ_formulas`, `not_esoQ_le_mtQ_formulas`, `atMostOne_not_interval_closed`, `existsUnique_not_interval_closed` |
| `Papers/arxiv_2404_17295/BranchingQuantifiers.lean` | §4 | `GeneralizedQuantifier.IsContinuous`, `GQ.branchingMonotone`, `GQ.branching`, `GQ.branching_iff_branchingMonotone_of_monotone`, `MtIndepQFormula`, `MtIndepQModels`, `mtIndepQModels_branching_indep`, `mtIndepQModels_branching_iff` |
| `Papers/arxiv_2404_17295/Errata.lean` | §2.1, §3, §4 | `not_mtModels_iff_teamEx_and_teamAll_of_mem_bv`, `not_mtModels_iff_teamEx_and_teamAll_of_nested_rebinding`, `not_mtQModels_gq_iff_teamEx_extendRelTuple`, `not_dqModels_gq_iff_of_mem_empty`, `not_mtQModels_iter_iff_of_mem_dom`, `not_branching_iff_of_mem_empty`, `not_branching_literal_formula_of_existsUnique` |
| `Papers/arxiv_2404_17295.lean` | All | Public umbrella module re-exporting all submodules |

## Formalization Notes

All locations below refer to the compiled source `quantifiers_by_teams_arxiv.tex` of Fredrik Engström, *"Generalized quantifiers using team semantics"* (`arXiv:2404.17295`, 2024-04-26). Each entry documents a mathematical discrepancy under the paper's standing assumptions, together with its compiling counterexample and sharp repair in `Papers.arxiv_2404_17295`.

### 1. Proposition `\label{lem2}` (Section 2.1, lines 545–554, proof lines 555–622)

### 1a. Missing disjointness and non-rebinding hypotheses in the single-variable equivalence

- **Statement in source**: Assumes only that `x ∈ dom(X)` does not occur in `φ` (a condition `dom(X) ∩ bv(φ) = ∅` is commented out on line 547), and asserts `X ⊨_mt φ ↔ (∃ x X ⊨_mt φ ∧ ∀ x X = ∃ x X)`. The inductive proof on lines 580–612 replaces `∃ y Y = ∃ y X` with `∃ y Y = X`, which requires `y ∉ dom(X)` throughout the recursion.
- **Counterexamples**:
  - Violating `dom(X) ∩ bv(φ) = ∅`: on `M = Bool`, `φ = ∃ 1 (1 = 1)` (where `0` does not occur in `φ` and `φ.NoNestedRebinding` holds), and `X = {(0 ↦ false, 1 ↦ false), (0 ↦ true, 1 ↦ true)}` with `dom(X) = {0, 1}`, `X ⊨_mt φ` holds whereas `∀ 0 X ≠ ∃ 0 X` (`Errata.not_mtModels_iff_teamEx_and_teamAll_of_mem_bv`).
  - Violating `NoNestedRebinding` even with `dom(X) ∩ bv(φ) = ∅`: on `M = Bool`, `φ = ∀ 1 ∃ 1 (1 = 1)`, and `X = {(0 ↦ false)}` with `dom(X) = {0}`, `X ⊨_mt φ` holds whereas `∀ 0 X ≠ ∃ 0 X` (`Errata.not_mtModels_iff_teamEx_and_teamAll_of_nested_rebinding`).
- **Repair**: Assuming `x ∈ dom(X)`, `x ∉ fv(φ)`, `x ∉ bv(φ)`, `Disjoint X.dom φ.bv`, and `φ.NoNestedRebinding`, the equivalence holds (`MtLogic.mtModels_iff_teamEx_and_teamAll`).

### 1b. Multi-variable `also` clause (`X ⊨_mt ∀ w̄ φ ↔ ∃ w̄ X ⊨_mt φ`)

- **Statement in source**: Lines 551–553 assert `X ⊨_mt ∀ w̄ φ ↔ ∃ w̄ X ⊨_mt φ` for `w̄ = dom(X) \ (fv(φ) ∪ bv(φ))`. The proof (lines 614–621) treats `∀ w̄` as a single simultaneous block quantifier (`∃ Y, ∀ w̄ Y = ∃ w̄ X ∧ Y ⊨_mt φ`), which differs from iterated unary quantification `∀ w₀ ∀ w₁ ...` once `|w̄| ≥ 2` and `|M| ≥ 2`.
- **Counterexample**: On any nontrivial structure `M` (`|M| ≥ 2`) with distinct variables `w₀, w₁, u`, `φ = (u = u)`, and a singleton team `X` on `{w₀, w₁, u}`, `X ⊨_mt ∀ w₀ ∀ w₁ (u = u)` holds (via an intermediate team `Y₁` whose `w₁`-projection is full while its `w₀`-universal projection is `∃ w₀ X`), whereas `∃ w₀ ∃ w₁ X ⊭_mt (u = u)` (`MtLogic.exists_not_mtModels_allList_iff_teamExList`).
- **Repairs**:
  - Single-variable equivalence `|w̄| ≤ 1`: `MtLogic.mtModels_all_iff_teamEx`, `MtLogic.mtModels_allList_iff_teamExList_of_length_le_one`.
  - Equivalence on subsingleton structures (`|M| = 1`): `MtLogic.mtModels_allList_iff_teamExList_of_subsingleton`.
  - Valid backward direction for all `w̄`: `MtLogic.mtModels_allList_of_mtModels_teamExList`.
  - Exact simultaneous block-quantifier equivalence (`∃ Y, w̄ ⊆ dom(Y) ∧ ∀ w̄ Y = ∃ w̄ X ∧ Y ⊨_mt φ ↔ ∃ w̄ X ⊨_mt φ`): `MtLogic.exists_teamAllList_eq_teamExList_iff_mtModels_teamExList`.

### 2. Team Existence Observation (Section 2.1, lines 624–625)

- **Statement in source**: "Observe also that for all `φ` there is a team `X` such that `M, X ⊨_mt φ`, this follows by an easy inductive argument."
- **Counterexample**: In the presence of external conjunction `∧`, `(x = x) ∧ (x ≠ x)` is satisfied by no team `X` on any domain (`MtLogic.not_exists_mtModels_extAnd`).
- **Repair**: Every `extAnd`-free formula `φ` (in particular every first-order `mt`-logic formula) is satisfied by some team on every prescribed finite domain (`MtLogic.exists_mtModels_of_noExtAnd`, `MtLogic.exists_mtModels_of_isFirstOrder`).

### 3. Section 2.2 Expressibility Claims: Propositions `\label{prop_indep}` (lines 678–683), `\label{prop_dep_atom}` (lines 720–725), Translation Proposition (lines 784–788), and Theorem (lines 819–821)

- **Root obstruction**: Every `mt`-logic formula is invariant under `L`-automorphisms (`Expressiveness.mtModels_mapEquiv`) and satisfies the **Interval Closure Theorem** (`Expressiveness.mtModels_interval_closure`): if `σ : M ≃[L] M`, `fv(φ) ⊆ dom(X)`, `X ⊨_mt φ`, and `X ⊆ U ⊆ X ∪ σ(X)`, then `U ⊨_mt φ`.
- **Specific proof gap in `\label{prop_indep}`**: Lines 692–697 identify `X ⊨_mt ⊤_{x̄, ȳ}` with `X = (∃ z̄ X)[M/z̄]`, whereas the Observation on lines 662–664 gives `X ⊨_mt ⊤_{x̄, ȳ}` iff `X = ∅` or `∃(x̄, ȳ) X` is full on `z̄`. (In addition, line 682 has the typo `dom(X) \ {x̄, ȳ, x̄}` for `dom(X) \ {x̄, ȳ, z̄}`, line 723 omits `y, z` from `⊤_{x̄, w̄}`, and lines 772–773 duplicate `f(w̄, φ)` in place of `f(w̄, ψ)`.)
- **Counterexamples**:
  - No `mt`-logic formula expresses conditional independence `1 ⊥_0 2` on `Fin 3` (`Expressiveness.no_mtFormula_condIndep`), refuting Proposition `\label{prop_indep}`.
  - No `mt`-logic formula expresses the unary dependence atom `D(0)` or binary dependence atom `D(0, 1)` on `Bool` (`Expressiveness.no_mtFormula_dep_unary`, `Expressiveness.no_mtFormula_dep_binary`), refuting Proposition `\label{prop_dep_atom}` and the general dependence-logic case of Proposition (lines 784–788).
  - The open-formula direction of Theorem (lines 819–821, `ESO ≤ mt`) is false: `depUnaryESO` expresses `D(0)` in `ESO`, whereas no `mt`-logic formula agrees with it even on `Bool` (`Expressiveness.not_eso_le_mt_formulas`).
- **Repairs**:
  - The upper bound `mt ≤ ESO` holds for both formulas and sentences (`ExistentialSecondOrder.exists_esoFormula_mtModels`, `ExistentialSecondOrder.exists_esoSentence_mtModels`).
  - The intersection characterization `X ⊨_d ȳ ⊥_{x̄} z̄ ↔ X = (∃ z̄ X)[M/z̄] ∩ (∃ ȳ X)[M/ȳ]` inside the proof of `\label{prop_indep}` holds (`DependenceLogic.modelsCondIndep_iff_inter_extendUniv`).
  - The translation `depTrans` (with lines 772–773 corrected) is sound and complete on the first-order fragment of dependence logic (`Expressiveness.depModels_iff_mtModels_depTrans_of_isFirstOrder`, `Expressiveness.depModels_iff_mtModels_depTrans_fv_of_isFirstOrder`).

### 4. Arity-Increasing Generalized Quantifier Lemma (Section 3, lines 871–875)

- **Statement in source**: Asserts `X ⊨_mt Q x̄ φ` iff there exists `F : {ε}[M/(dom(X) \ {x̄})] → P(M^k)` with `F(s) ∈ Q_M ↔ s ∈ ∃ x̄ X` and `(∃ x̄ X)[F/x̄] ⊨_mt φ`.
- **Issue**: Applying `[F/x̄]` to `∃ x̄ X` rather than to the full base team `{ε}[M/(dom(X) \ {x̄})]` discards fibers `F(s)` for assignments `s ∉ ∃ x̄ X`.
- **Counterexample**: On `M = Bool` with `Q = ∀`, `X = ∅_{1}`, and `φ = (0 = 1)`, `X ⊨_mt ∀ 0 (0 = 1)` holds (witnessed by `Y = ⟦0 = 1⟧_{{0, 1}}`), yet `(∃ 0 X)[F/0] = ∅_{{0, 1}} ⊭_mt (0 = 1)` for every `F` (`Errata.not_mtQModels_gq_iff_teamEx_extendRelTuple`).
- **Repair**: Extending the full base team `DomTeam.full (X.dom \ tupleFinset xs)` by `F` gives the exact equivalence for every generalized quantifier `Q` and injective tuple `xs` (`GeneralizedQuantifiers.mtQModels_gq_iff_full`).

### 5. Monotone Generalized Quantifiers in Dependence Logic (Section 3, lines 907–911)

- **Statement in source**: Asserts that for any monotone increasing quantifier `Q` of type `⟨n⟩`, `X ⊨_d Q x̄ φ` iff there exists `Y` with `x̄ ∈ dom(Y)`, `Q x̄ Y = ∃ x̄ X`, and `Y ⊨_d φ`.
- **Issue**: Fails when `∅ ∈ Q_M` (the always-true quantifier `Q_M = P(M^n)` is monotone increasing and has `∅ ∈ Q_M`), because `s ∉ ∃ x̄ X` still produces empty fiber `∅ ∈ Q_M` in `Q x̄ Y`.
- **Counterexample**: On `M = Bool` with the monotone increasing quantifier `GQ.top` (`R ∈ Q_M` for all `R`), `X = ∅_{1}`, and `φ = (0 = 0)`, `X ⊨_d Q 0 (0 = 0)` holds yet no `Y` satisfies `Q 0 Y = ∃ 0 X = ∅_{1}` (`Errata.not_dqModels_gq_iff_of_mem_empty`).
- **Repair**: Assuming `¬ (Q i).mem M ∅` (and injective `xs`), the equivalence holds (`GeneralizedQuantifiers.dqModels_gq_iff_of_not_mem_empty`).

### 6. Expressiveness of `mt(Q)` for Monotone Increasing `Q` (Section 3, Theorem, lines 945–948)

- **Statement in source**: Asserts that `mt(Q)` for monotone increasing `Q` has the same expressive strength as `D(Q)` and `ESO(Q)`, relying on the Section 2.2 interpretation of `D` in `mt`.
- **Counterexample**: Automorphism invariance and the Interval Closure Theorem extend to `mt(Q)` for every monotone increasing quantifier family `Q` (`GeneralizedQuantifiersSep.mtQModels_mapEquiv`, `GeneralizedQuantifiersSep.mtQModels_interval_closure`). Hence no `mt(Q)` formula expresses `D(0)` on `ULift Bool`, refuting formula-level `D(Q) ≤ mt(Q)` and `ESO(Q) ≤ mt(Q)` (`GeneralizedQuantifiersSep.no_mtQFormula_dep_unary`, `GeneralizedQuantifiersSep.not_dq_le_mtQ_formulas`, `GeneralizedQuantifiersSep.not_esoQ_le_mtQ_formulas`). (Non-monotone quantifiers such as `∃≤1` and `∃!` do not satisfy interval closure: `atMostOne_not_interval_closed`, `existsUnique_not_interval_closed`.)
- **Repair**: Both upper bounds `mt(Q) ≤ ESO(Q)` and `D(Q) ≤ ESO(Q)` hold unconditionally for arbitrary quantifier families `Q`, on both formulas and sentences (`GeneralizedQuantifiersESO.exists_esoQFormula_mtQModels`, `exists_esoQSentence_mtQModels`, `exists_esoQFormula_dqModels`, `exists_esoQSentence_dqModels`).

### 7. Iterated Quantifiers Theorem (Section 3, lines 958–966)

- **Statement in source**: Asserts `M, X ⊨_mt (Q · Q') x y φ ↔ M, X ⊨_mt Q x Q' x φ` for all type-`⟨1⟩` quantifiers `Q, Q'`.
- **Issues**: First, line 961 contains a typographical repetition `Q x Q' x φ` for `Q x Q' y φ` (cf. line 963). Second, even after correcting to `Q x Q' y φ` with `x ≠ y`, the equivalence fails when `y ∈ dom(X)`, because the outer `Q x` retains `y` in the intermediate team domain whereas `(Q · Q') x y` projects out both `x` and `y` via `∃ x y X`.
- **Counterexample**: On `M = Bool` with `Q = ∀`, `Q' = ∃`, `x = 0`, `y = 1`, `X = ∅_{1}` (`1 ∈ dom(X)`), and `φ = (0 = 1)`, `X ⊨_mt ∀ 0 ∃ 1 (0 = 1)` holds whereas `X ⊨_mt (∀ · ∃) 0 1 (0 = 1)` fails (`Errata.not_mtQModels_iter_iff_of_mem_dom`).
- **Repair**: Assuming `x ≠ y` and `y ∉ dom(X)`, the equivalence `M, X ⊨_mt (Q · Q') x y φ ↔ M, X ⊨_mt Q x Q' y φ` holds (`GeneralizedQuantifiers.mtQModels_iter_iff`), together with the unconditional team-operator identity `DomTeam.teamGQ_iter`.

### 8. Branching Quantifiers Proposition `\label{branchingformula}` (Section 4, lines 1008–1031)

- **Statement in source**: For continuous type-`⟨1⟩` quantifiers `Q₁, Q₂` and first-order `φ`, asserts `M ⊨_mt Br(Q₁, Q₂) x y φ` iff
  `M ⊨_mt Q₁ x Q₂ y Q₁ z Q₂ w (x ⊥ y ∧ xy ⊥ z ∧ xyz ⊥ w ∧ (φ(x, y) ⩟ ⊤_{xyzw}) ∧ (φ(z, w) ⩣ ⊤_{xyzw}))`.
- **Issues**:
  1. The independence atoms `x ⊥ y`, `xy ⊥ z`, `xyz ⊥ w` are not expressible in pure `mt`-logic (Erratum 3), so the formula belongs to `mt(Q₁, Q₂, ⊥)` (`MtIndepQFormula`).
  2. When `∅ ∈ Q₁_M` and `∅ ∈ Q₂_M`, the four-quantifier prefix admits non-product alternating witnesses (e.g., `∅_{x}`, `full {x, y}`, `∅_{x, y, z}`, `full {x, y, z, w}`), breaking the characterization on line 1018–1020.
  3. In the final conjunct `φ(z, w) ⩣ ⊤_{xyzw}` (line 1013; also misprinted with `⩟` on line 1024 and swapped indices on line 1028), `Y ⊨_mt φ(z, w)` on domain `{x, y, z, w}` equals `M × M × R`, so `A × B × C × D = Y ∪ Z` requires `M × M × R ⊆ A × B × C × D`, which forces `A = B = M` whenever `R ≠ ∅` rather than merely `R ⊆ C × D`.
- **Counterexamples**:
  - Continuous quantifiers with `∅ ∈ Q_M`: with `Q₁ = Q₂ = GQ.empty` (`¬∃`, continuous) and `φ = (0 = 0)` on `Bool`, `Br(Q₁, Q₂) 0 1 φ` is false while both the literal formula and the repaired formula (without `¬ Q ∅`) hold (`Errata.not_branching_iff_of_mem_empty`).
  - Literal final conjunct even with `∅ ∉ Q_M`: over `(Bool, P)` with `P(false)` only, `Q₁ = Q₂ = ∃!` (continuous, `∅ ∉ (∃!)_Bool`), and `φ(0, 1) = P(0) ⩟ P(1)`, `Br(∃!, ∃!) 0 1 φ` holds (via `{false} × {false}`), whereas the paper's literal formula with `φ(2, 3) ⩣ ⊤_{0123}` fails (`Errata.not_branching_literal_formula_of_existsUnique`).
- **Repair**: In `mt(Q₁, Q₂, ⊥)`, assuming `¬ Q₁.mem M ∅`, `¬ Q₂.mem M ∅`, pairwise distinct `x, y, z, w`, and untangled first-order `φ` with `fv(φ) ⊆ {x, y}` and `bv(φ)` disjoint from `{x, y, z, w}`, replacing the final conjunct by `∃ x ∃ y (φ(z, w) ⩣ ⊤_{zw})` yields an exact equivalence (`BranchingQuantifiers.mtIndepQModels_branching_iff`).
