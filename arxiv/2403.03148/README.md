# Obligations and Permissions, Algebraically (`arXiv:2403.03148v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint *Obligations and permissions,
algebraically* by Andrea De Domenico, Ali Farjami, Krishna Manoorkar, Alessandra Palmigiano, Mattia
Panettiere, and Xiaolong Wang (`arXiv:2403.03148v2`). All definitions, lemmas, propositions,
theorems, corollaries, and counterexample witnesses in `Papers.arxiv_2403_03148` are verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms or
external megatheorems.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing *Obligations and
permissions, algebraically* by Andrea De Domenico, Ali Farjami, Krishna Manoorkar, Alessandra
Palmigiano, Mattia Panettiere, and Xiaolong Wang (`arXiv:2403.03148v2`,
`manuscript.tex`). Each item below cites the compiled location in
`arXiv:2403.03148v2`, gives a counterexample verified in Lean 4 under all standing and local
assumptions of the paper, and points to the amended theorem proved in `Papers/arxiv_2403_03148/`.

---

### 1. Unlabelled Corollary A.12 (`manuscript.tex` lines 4062–4070) and Full g-Models (`manuscript.tex` lines 255–256)

- **Compiled statement**: Section 2.1 (`manuscript.tex` lines 255–256) defines a generalized model
  `(A, G)` of `L = (Fm, ⊢)` to be *full* solely by the condition `⊢ = ⊨_G`
  (`Papers.arxiv_2403_03148.IsFullGModel`). Unlabelled Corollary A.12 (`manuscript.tex` lines
  4062–4070) states that every selfextensional, disjunctive, super-compact logic is fully
  selfextensional (`Papers.arxiv_2403_03148.IsFullySelfextensional`, meaning that the Frege
  relation `≡_G` is an `L`-congruence on every full g-model `(A, G)`), citing Font and Jansana, *A
  General Algebraic Semantics for Sentential Logics*, Proposition 2.40.
- **Note**: In Font and Jansana (Definition 2.9 / Proposition 2.40, invoked in the proof at
  `manuscript.tex` lines 4068–4070), a g-model `(A, G)` is *full* when `G` is the inverse image
  along the Tarski reduction `A → A / Ω̃(G)` of the *entire* family `Fi_L(A / Ω̃(G))` of `L`-filters
  (`Papers.arxiv_2403_03148.IsFontJansanaFullGModel`). Under `⊢ = ⊨_G` alone, a proper
  sub-closure-system `G ⊊ Fi_L(A)` can still induce `⊨_G = ⊢` while failing to make `≡_G` a
  congruence with respect to unary operations.
- **Counterexample**: `Papers.arxiv_2403_03148.cor_A_12_literal_counterexample` (in
  `Papers/arxiv_2403_03148/LogicErrataCounterexamples.lean`) constructs an algebraic signature with
  a binary disjunction `∨` and unary projection `f(x, y) = (y, y)` on `Bool × Bool`, equipped with
  `G = {{(1, 0), (1, 1)}, Bool × Bool}`, yielding a disjunctive, super-compact, selfextensional
  consequence relation `R` with `(Bool × Bool, G)` a literal full g-model (`gModelRel = R`) whose
  Frege relation fails to be a congruence for `f`.
- **Formalized statement**: `Papers.arxiv_2403_03148.fregeRel_congr_of_isFontJansanaFull` (in
  `Papers/arxiv_2403_03148/DisjunctiveLogics.lean`) proves that for any super-compact
  selfextensional disjunctive logic, `≡_G` is an `L`-congruence on every Font–Jansana full g-model.

---

### 2. Unlabelled Proposition 2.3 (`manuscript.tex` lines 490–508) for `D_2^c` and `D_4^c`

- **Compiled statement**: Unlabelled Proposition 2.3 (`manuscript.tex` lines 490–508, citing
  `[19, Corollary 4.9]` without proof) states that if `L` satisfies `∧_P, ∨_S, ⊤_P, ⊥_P, ¬_W`, then
  `D_1^c, …, D_4^c` satisfy the dual closure rules in the table at lines 496–508 — in particular,
  `(OR)^◁` (`(α, φ), (β, φ) ∈ D_i^c ⇒ (α ∧ β, φ) ∈ D_i^c`, line 505) for `D_2^c` and `D_4^c`, and
  `(CT)^◁` (which uses syntactic co-implication `⪽`, tacitly presupposing `⪽_P` from lines 281 and
  297) for `D_3^c` and `D_4^c` (line 506).
- **Note**: Deriving `(OR)^◁` for `D_2^c` and `D_4^c` requires the De Morgan entailment
  `¬(α ∧ β) ⊢ ¬α ∨ ¬β` of Lemma 2.1(2) (`manuscript.tex` line 302), whose hypothesis explicitly
  includes left-involutive negation `¬_Il` (`Cn(φ) ⊆ Cn(¬¬φ)`), together with `¬_A`
  (`Cn(φ, ¬φ) = Fm`) and `¬_S` (`Cn(φ, ψ) = Fm ⇒ ¬ψ ∈ Cn(φ)`). Without `¬_Il` — even when `¬_A`,
  `¬_S`, and `⪽_P` all hold in addition to `∧_P, ∨_S, ⊤_P, ⊥_P, ¬_W` — `(OR)^◁` fails for both
  `D_2^c` and `D_4^c`.
- **Counterexample**:
  `Papers.arxiv_2403_03148.prop_2_2_even_without_leftInvol_counterexample` (in
  `Papers/arxiv_2403_03148/LogicErrataCounterexamples.lean`) realizes bi-Heyting consequence on the
  5-element open-set frame `TopologicalSpace.Opens Top1Pt` on a 3-point space
  (`{∅, {0}, {1}, {0, 1}, {0, 1, 2}}`), satisfying `IsSelfextensional` and all of
  `∧_P, ∨_S, ⪽_P, ⊤_P, ⊥_P, ¬_W, ¬_A, ¬_S`, and exhibits a normative system `N` for which both
  `(D_{N_2})ᶜ` and `(D_{N_4})ᶜ` violate `(OR)^◁`.
- **Formalized statement**: `Papers.arxiv_2403_03148.dualNegPermCompl_prop2_2_even_or` (in
  `Papers/arxiv_2403_03148/NormativeSystems.lean`) proves `(OR)^◁` for `D_2^c` and `D_4^c` when
  `¬_Il` is included alongside `∧_P, ∨_S, ¬_W, ¬_A, ¬_S`.

---

### 3. Definition 3.1 (`manuscript.tex` line 890), Proposition 5.1(2)(ii) (line 1732), and Proposition 6.12(iv) (line 3237) — Orientation of `(SL2)`

- **Compiled statement**: Definition 3.1 (`manuscript.tex` line 826; table row at line 890) writes
  `(SL2)` as
  `b ∧ c ≺ a ⇒ ∃ b', c' (b' ≺ b & c' ≺ c & b' ∧ c' ≺ a)`
  (`Papers.arxiv_2403_03148.SubordSL2Literal`). Proposition 5.1(2)(ii) (`line 1732`) claims
  `(SL2)` is equivalent to `∀ a b, ◇^σ(◇ a ∧ ◇ b) ≤ ◇(a ∧ b)`, and Proposition 6.12(iv) (`line
  3237`, proof at lines 3287–3296) claims `(SL2)` is characterized on `J^∞(A^δ)` by
  `∀ i j k i', R_≺(i', k) ∧ R_≺(i, i') ∧ R_≺(j, i') ⇒ ∃ j', R_≺(j', k) ∧ i ⊑ j' ∧ j ⊑ j'`.
- **Note**: In Definition 3.1, `(SL2)` was partially dualized from `(SL1)`
  (`a ≺ b ∨ c ⇒ ∃ b', c' (b' ≺ b & c' ≺ c & a ≺ b' ∨ c')`) on the outer atoms `b ∧ c ≺ a` and
  `b' ∧ c' ≺ a`, while leaving `b' ≺ b & c' ≺ c` unreversed instead of matching `(P5)`
  (`manuscript.tex` line 544) and the paper's own proofs (`manuscript.tex` lines 1868 and 3287):
  `b ∧ c ≺ a ⇒ ∃ b', c' (b ≺ b' & c ≺ c' & b' ∧ c' ≺ a)`
  (`Papers.arxiv_2403_03148.SubordSL2`). Under `SubordSL2Literal`, taking `b' = c' = ⊥` makes
  `SubordSL2Literal` hold whenever `⊥ ≺ x` for all `x`, even when `◇^σ(◇ a ∧ ◇ b) ≤ ◇(a ∧ b)` and
  the dual-space condition fail.
- **Counterexample**: `Papers.arxiv_2403_03148.subord_SL2_literal_counterexample` (in
  `Papers/arxiv_2403_03148/ErrataCounterexamples.lean`) shows that on the Boolean algebra
  `Bool × Bool`, the subordination relation `x ≺ y ↔ x = ⊥ ∨ y = ⊤` satisfies `IsSubordAlg`,
  `IsNormalSubord`, and `SubordSL2Literal`, while violating `SubordSL2`, Proposition 5.1(2)(ii),
  and Proposition 6.12(iv).
- **Amended theorems**: `Papers.arxiv_2403_03148.prop_5_1_2_ii` (in
  `Papers/arxiv_2403_03148/SubordCorrespondence.lean`) and
  `Papers.arxiv_2403_03148.prop_6_10_more_dual_subord` (in
  `Papers/arxiv_2403_03148/DualSpacesAndQuasiModal.lean`) prove both characterizations for
  `SubordSL2`.

---

### 4. Unlabelled Corollary 3.14 (`manuscript.tex` lines 1219–1228)

- **Compiled statement**: Unlabelled Corollary 3.14 (`manuscript.tex` lines 1219–1228) states that
  under the hypotheses of Proposition 3.12 (`manuscript.tex` lines 1194–1200: a selfextensional
  logic `L` satisfying `∧_P, ⊥_P, ¬_A, ¬_S`, with `A ∈ Alg(L)`), for every
  `X ∈ {(⊤), (⊥), (SB), (SF), (SI), (WO), (DD), (UD), (AND), (OR)}`, `(A, ≺) ⊨ X` holds iff
  `(A, C_≺) ⊨ X^▷` (item 1) and iff `(A, D_≺) ⊨ X^◁` (item 2).
- **Note**: Proposition 3.12 identifies `a ¬C_≺ b ↔ a ≺ ¬b` (under `(WO)`) and
  `a ¬D_≺ b ↔ ¬a ≺ b` (under `(SI)`), where `¬` under `∧_P, ⊥_P, ¬_A, ¬_S` need only behave like
  pseudocomplementation (`b ≤ ¬a ↔ a ∧ b = ⊥`) and need neither be involutive (`¬¬x = x`) nor
  satisfy `¬(x ∧ y) = ¬x ∨ ¬y`. Without involutivity, conditions on values `¬b` or arguments `¬a`
  do not determine `≺` on non-regular elements.
- **Verified counterexamples**: `Papers.arxiv_2403_03148.cor_3_5_noninvol_counterexamples` (in
  `Papers/arxiv_2403_03148/LogicErrataCounterexamples.lean`) constructs two 5-element open-set
  Heyting algebras `TopologicalSpace.Opens Top2Pt` and `TopologicalSpace.Opens Top1Pt` on 3-point
  spaces (each belonging to `Alg(L)` for a selfextensional logic satisfying all of
  `∧_P, ∨_S, ⊤_P, ⊥_P, ¬_W, ¬_A, ¬_S`) together with proto-subordination relations satisfying both
  `(SI)` and `(WO)` such that:
  - on `Opens Top2Pt`, `C_≺` satisfies `(AND)^▷` (`PrecontactAND`) while `≺` violates `(AND)`
    (`SubordAND`), giving a counterexample to Corollary 3.14(1);
  - on `Opens Top1Pt`, `≺` satisfies `(OR)` (`SubordOR`) while `D_≺` violates `(OR)^◁`
    (`DualPrecontactOR`), giving a counterexample to Corollary 3.14(2).
- **Amended theorems**: `Papers.arxiv_2403_03148.cor_3_5_invol` and
  `Papers.arxiv_2403_03148.cor_3_5_boolean` (in
  `Papers/arxiv_2403_03148/ProtoRelationalAlgebras.lean`) prove all 20 equivalences under an
  involutive De Morgan negation (and hence on all Boolean algebras).

---

### 5. Corollary 4.6 (`manuscript.tex` lines 1590–1616)

- **Compiled statement**: Corollary 4.6 states that for any *defined* proto-subordination,
  proto-precontact, or dual proto-precontact algebra `B`, `B` is monotone/antitone (resp. regular,
  normal) if and only if its associated slanted algebra `B^*` is monotone/antitone (resp. regular,
  normal).
- **Note**: The proof cites Lemmas 4.4 and 4.5, and Lemma 4.5 (`manuscript.tex` lines 1468–1588)
  explicitly assumes `(SI)` and `(WO)` in addition to definedness so that Lemma 4.2(ii)/(iii)
  (`a ≺ b ↔ ◇ a ≤ b ↔ a ≤ ■ b`) applies. Under definedness alone, different relations can collapse
  to the same constant slanted operators without satisfying `(SI)` or `(WO)`.
- **Verified counterexamples**: `Papers.arxiv_2403_03148.cor_4_5_defined_counterexamples` (in
  `Papers/arxiv_2403_03148/ErrataCounterexamples.lean`) constructs defined proto-subordination,
  proto-precontact, and dual proto-precontact relations on `Bool` whose associated slanted algebras
  are normal, while the underlying relations fail to be monotone/antitone, regular, or normal.
- **Amended theorems**: `Papers.arxiv_2403_03148.cor_4_5_1_i`,
  `Papers.arxiv_2403_03148.cor_4_5_1_reg_norm`, `Papers.arxiv_2403_03148.cor_4_5_2_anti`,
  `Papers.arxiv_2403_03148.cor_4_5_2_reg`, `Papers.arxiv_2403_03148.cor_4_5_2_reg_norm`,
  `Papers.arxiv_2403_03148.cor_4_5_3_anti`, `Papers.arxiv_2403_03148.cor_4_5_3_reg`, and
  `Papers.arxiv_2403_03148.cor_4_5_3_reg_norm` (in
  `Papers/arxiv_2403_03148/RelationalSlantedBridge.lean`) prove the equivalences under `(SI)` and
  `(WO)`.

---

### 6. Proposition 5.1(4)(i) and Proposition 5.1(5)(i) (`manuscript.tex` lines 1743–1750)

- **Compiled statement**: For a monotone proto-subordination algebra `(A, ≺)` with unary `¬`
  satisfying `¬a ≤ b ↔ ¬b ≤ a` (item 4) or `a ≤ ¬b ↔ b ≤ ¬a` (item 5), Proposition 5.1(4)(i) and
  5.1(5)(i) claim `(S6)` (`a ≺ b ⇒ ¬b ≺ ¬a`) is equivalent to the *equality* `¬^σ ◇ a = ■ ¬a`
  (item 4) and `◇ ¬a = ¬^π ■ a` (item 5).
- **Note**: Under Galois adjunction without involutivity (such as co-Heyting supplement or
  Heyting pseudocomplement), `(S6)` is equivalent to the single inequality `¬^σ ◇ a ≤ ■ ¬a` (item
  4) and `◇ ¬a ≤ ¬^π ■ a` (item 5); the reverse inequality corresponds to the converse implication
  `¬b ≺ ¬a ⇒ a ≺ b` when `¬` is involutive.
- **Verified counterexamples**: `Papers.arxiv_2403_03148.prop_5_1_4_5_noninvol_counterexamples`
  (in `Papers/arxiv_2403_03148/ErrataCounterexamples.lean`) exhibits a normal subordination
  relation on the 3-element chain `Fin 3` satisfying `(S6)` for both the co-Heyting supplement and
  the Heyting pseudocomplement for which `¬^σ ◇ 1 < ■ ¬1` and `◇ ¬1 < ¬^π ■ 1`.
- **Amended theorems**: `Papers.arxiv_2403_03148.prop_5_1_4_i` and
  `Papers.arxiv_2403_03148.prop_5_1_5_i` (in
  `Papers/arxiv_2403_03148/SubordCorrespondence.lean`) prove both the sharp one-way equivalence
  under Galois adjunction alone and the equality equivalence when `¬` is involutive.

---

### 7. Section 6.1 Closure Table and Proposition 6.1(5)–(6) (`manuscript.tex` lines 2696–2697 and 2713–2715)

- **Compiled statement**: The table defining `≺_1, …, ≺_6` (`manuscript.tex` lines 2690–2699) lists
  `(⊥), (SI), (WO), (OR)` for `≺_5` (`Papers.arxiv_2403_03148.subordOut5Literal`) and
  `(⊥), (SI), (WO), (OR), (DCT)` for `≺_6`, omitting `(AND)` (whereas `≺_1, ≺_2, ≺_3, ≺_4` all
  include `(AND)`). Proposition 6.1(5)–(6) states that the slanted operator `◇_5` (resp. `◇_6`) is
  the largest normal (or `◇`-regular/normal) c-slanted map dominated by `◇` (and satisfying `(DCT)`
  for `◇_6`).
- **Note**: By Lemma 3.2 and Definition 4.1, `◇_i a = ⋀ ≺_i[a]` is guaranteed to be
  closed in `A^δ` and to preserve binary joins (`◇_i(x ⊔ y) = ◇_i x ⊔ ◇_i y` via Lemma 4.5(1)(ii))
  only when `≺_i` is downward-directed `(DD)` (implied by `(AND)`). Without `(AND)`, `≺_5` and
  `≺_6` can fail `(DD)` and `◇_i(x ⊔ y) = ◇_i x ⊔ ◇_i y`.
- **Counterexample**: `Papers.arxiv_2403_03148.prop_6_1_5_6_literal_counterexample` (in
  `Papers/arxiv_2403_03148/ErrataCounterexamples.lean`) constructs a defined proto-subordination on
  the 5-element bounded modular lattice `M_3` whose literal closures `≺_5` and `≺_6` coincide, fail
  `(DD)`, and violate `◇(e₁ ⊔ e₂) = ◇ e₁ ⊔ ◇ e₂`.
- **Amended theorems**: `Papers.arxiv_2403_03148.prop_6_1_5` and
  `Papers.arxiv_2403_03148.prop_6_1_6` (in `Papers/arxiv_2403_03148/OutputOperators.lean`) include
  `(AND)` in `subordOut 4` and `subordOut 5` and prove the extremal characterizations.

---

### 8. Proposition 6.13(ii)–(iii) (`manuscript.tex` lines 3299–3316)

- **Compiled statement**: For a precontact distributive lattice `(A, C)` with dual precontact space
  `C_* = ((J^∞(A^δ), ⊑), R_{C^c})` where `R_{C^c}(j, i) ↔ ▷^π j ≤ κ(i)` (Definition 6.10,
  `manuscript.tex` lines 2931–2936), Proposition 6.13 (lines 3299–3316) states in item (ii)
  `(SFN) ↔ ∀ j, R_{C^c}(j, j)` and in item (iii)
  `(ALT)^▷ ↔ ∀ j k i, (R_{C^c}(i, j) & R_{C^c}(i, k)) ⇒ R_{C^c}(k, j)`.
- **Note**: In item (ii), `∀ j, R_{C^c}(j, j)` is the reflexivity condition that already
  characterizes `(NS)` in item (i) (`line 3304`), whereas `(SFN)` (`∀ a, ⊤ ≤ a ⊔ ▷ a`, which by
  meet-density of `M^∞(A^δ)` is equivalent to `∀ m ∈ M^∞(A^δ), ¬ (▷^π m ≤ m)`, `manuscript.tex`
  line 3323) translates via `m = κ(j)` and `u ≤ κ(j) ↔ ¬ (j ≤ u)` to
  `∀ j ∈ J^∞(A^δ), j ≤ ▷^π(κ(j))` (equivalently `¬ (▷^π(κ(j)) ≤ κ(j))`). In item (iii), the proof
  translates `i ≤ ▷^π k` as `R_{C^c}(i, k)` rather than `R_{C^c}(k, i)`, reversing the two arguments
  of `R_{C^c}` relative to Definition 6.10; the corresponding relational condition is
  `∀ j k i, (R_{C^c}(j, i) & R_{C^c}(k, i)) ⇒ R_{C^c}(j, k)`.
- **Verified counterexamples**: `Papers.arxiv_2403_03148.prop_6_11_ii_iii_literal_counterexamples`
  (in `Papers/arxiv_2403_03148/ErrataCounterexamples.lean`) constructs precontact relations on the
  bounded distributive lattice `Fin 3` refuting both directions of the literal formulas in items
  (ii) and (iii).
- **Formalized statement**: `Papers.arxiv_2403_03148.prop_6_11_precontact_space` (in
  `Papers/arxiv_2403_03148/DualSpacesAndQuasiModal.lean`) proves the dual-space equivalences for
  items (i)–(iv) (and `Papers.arxiv_2403_03148.prop_6_11_iv_literal` additionally verifies that
  the literal formula in item (iv) holds on all precontact lattices because both sides are
  unconditionally satisfied under `(SI)^▷`).

## Source & Attribution

- **Title**: *Obligations and permissions, algebraically*
- **Author(s)**: Andrea De Domenico, Ali Farjami, Krishna Manoorkar, Alessandra Palmigiano, Mattia Panettiere, Xiaolong Wang
- **Copyright**: Copyright © 2024 Andrea De Domenico, Ali Farjami, Krishna Manoorkar, Alessandra Palmigiano, Mattia Panettiere, Xiaolong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03148 (`arXiv:2403.03148`, version `arXiv:2403.03148v2`, submitted 2024-03-05); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Architecture

The formalization covers Sections 2–6 and Appendix A of `arXiv:2403.03148v2`, building on upstream
carriers in `Mathlib` and `PaperLib` (`FirstOrder.Language.Term`, `FirstOrder.Language.Congruence`,
`FirstOrder.Language.classHSP`, `MatrixLogic.SetFmlaRelation`,
`BooleanContactAlgebra.IsContactRelation`, `TopologicalSpace.RegularCloseds.contact`,
`Order.Concept`, `Order.PFilter`, `Order.Ideal`, `HeytingAlgebra`, `CoheytingAlgebra`,
`BiheytingAlgebra`, `CompleteSupIrred`, `CompleteInfIrred`) together with general canonical
extension theory in `PaperLib.Order.Lattice.CanonicalExtension.{Defs,Basic,Negation,Distrib}`:

| Module | Paper Section(s) | Summary of Formalized Results |
|:--- |:--- |:--- |
| `SelfextensionalLogic.lean` | §2.1 | Structural consequence relations, selfextensionality, Lindenbaum–Tarski algebras, generalized models, Frege and Tarski relations, Font–Jansana strict surjective reduction, `Alg(L) ⊆ K_L`, connective properties, Lemma 2.1 (`lemma2_1_1`–`lemma2_1_3`). |
| `DisjunctiveLogics.lean` | Appendix A | Disjunctive logics (Def. A.1), join-semilattice-based logics and varieties `V(L) = K_L` (Props. A.2–A.10), super-compactness and `V(L) = K_L = Alg(L)` (Prop. A.11), repaired Cor. A.12 (`fregeRel_congr_of_isFontJansanaFull`). |
| `NormativeSystems.lean` | §2.2 | Normative systems, internal coherence, almost inclusion `⊆_c`, closure systems `N_1..N_4`, output operators `out_1^N..out_4^N`, negative and dual negative permissions `P_N, D_N`, Props. 2.2–2.3 (`negPermCompl_prop2_1`, `dualNegPermCompl_prop2_2_base`, `dualNegPermCompl_prop2_2_odd`, `dualNegPermCompl_prop2_2_even_or`). |
| `RelationalAlgebras.lean` | §2.3 | Precontact, contact, connected precontact, strong proximity, subordination, de Vries compingent (`RegularCloseds X`), and dual precontact algebras; equivalence with `BooleanContactAlgebra.IsContactRelation`; Boolean bijections `S_▷, C^▷, S_◁, D^◁`; topological models `(S_X, C_X, D_X)` and Lemma 2.4 (`lemma2_3`). |
| `SlantedAlgebras.lean` | §2.4 | Canonical-extension background and existential Ackermann lemmas (Props. 2.6–2.7); slanted algebras in `τ_{◇,■}`, `τ_{▷,▶}`, `τ_{◁,◀}` and their `σ`/`π`-extensions (Defs. 2.8–2.9); lifted tense adjunctions (Lemma 2.10, Cor. 2.11); slanted `L_τ`-algebras and validity (Def. 2.12). |
| `ProtoRelationalAlgebras.lean` | §3.1–§3.4 | Proto-subordination, proto-precontact, and dual proto-precontact hierarchies (Def. 3.1, Lemmas 3.2–3.3, 3.6–3.7, 3.9–3.10), proto characterizations of strong proximity and compingent algebras, I/O models, compatible negative and dual negative precontacts `C_≺, D_≺` (Prop. 3.12, repaired Cor. 3.14), internal coherence. |
| `RelationalSlantedBridge.lean` | §4 | Slanted operators `◇, ■, ▷, ▶, ◁, ◀` associated with defined relational algebras (Def. 4.1), relational-slanted equivalences (Lemma 4.2, Cor. 4.3, Lemmas 4.4–4.5, repaired Cor. 4.6), directed compactness and Ackermann decompositions (Lemma 4.7), canonical `SlantedLAlg` bundles `S^*, C^*, D^*` and `slantedValid` bridges. |
| `SubordCorrespondence.lean` | §5 | Slanted modal correspondence for proto-subordination conditions (Prop. 5.1 and Remark 5.2, including sharp Galois and involutive forms of items 4(i) and 5(i)). |
| `PrecontactCorrespondence.lean` | §5 | Slanted modal correspondence for proto-precontact and dual proto-precontact conditions (Props. 5.3–5.4). |
| `PolyCorrespondence.lean` | §5 | Slanted modal correspondence for bi-subordination algebras (`(P1)`, `(P2)`, composition laws; Prop. 5.5) and sp-/sdp-algebras (`(INC)`, `(CS1)`, `(CS2)`, `(CT)^↓`, `(CT)^▷`, `(CT)^◁`; Prop. 5.6). |
| `OutputOperators.lean` | §6.1–§6.2 | Extremal slanted characterizations of `prec_1..prec_6`, `C_1..C_4`, and `D_1..D_4` (Props. 6.1, 6.3–6.4); static positive permissions `S^{(R)}(≺, C)` (Defs. 6.5–6.6), updirected closure (Prop. 6.7), and Heyting cross-coherence (`crossCoherent_heyting_iff`, `isCrossCoherent_heyting_modal_iff`). |
| `DualSpacesAndQuasiModal.lean` | §6.3 | Complete join/meet preservation of lifted tense operators; Priestley and canonical-extension subordination, precontact, and dual precontact spaces (Defs. 6.8, 6.10); isomorphism (Lemma 6.9); Celani's correspondence (Prop. 6.11) and extended correspondence theorems (Props. 6.12–6.13). |
| `QuasiModalOperators.lean` | §6.4 | Quasi-modal operators `Δ_{≺₁}`, `∇_{≺₂}`, filter-ideal operations `⊙, ⊕` and interior/closure identifications, four-way `List.TFAE` characterizations of `(P1)` and `(P2)` (`bisubord_P1_tfae`, `bisubord_P2_tfae`). |
| `LogicErrataCounterexamples.lean` | §2.1–§3.4, App. A | Counterexamples accompanying `## Formalization Notes` for Cor. A.12, Prop. 2.3 (even cases without `¬_Il`), and Cor. 3.14 (without involutive negation). |
| `ErrataCounterexamples.lean` | §3.1, §4–§6.3 | Counterexamples accompanying `## Formalization Notes` for literal `(SL2)`, Cor. 4.6 under definedness alone, Prop. 5.1(4)(i)/5.1(5)(i) without involutivity, Prop. 6.1(5)–(6) without `(AND)`, and Prop. 6.13(ii)–(iii). |

See `## Formalization Notes` for detailed formalization notes on statement discrepancies in `arXiv:2403.03148v2`,
their amended statements, and the corresponding counterexample declarations.
