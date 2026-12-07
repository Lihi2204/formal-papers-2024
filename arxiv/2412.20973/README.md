# Formalization of "A Qualitative Analysis of Kernel Extension for Higher Order Proof Checking"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shuai Wang, *A Qualitative Analysis of Kernel Extension for Higher Order Proof Checking* (`arXiv:2412.20973`). All mathematical definitions, kernel equivalence theorems, soundness and consistency theorems, dependency-graph analyses, intensional-model sharpness results, universal proof-size lower bounds, and Holide/Dedukti translation theorems are proved unconditionally under standard Lean axioms. Section 4.2 (Table 3, `main.tex:1421-1450`) reports empirical `gzip`-compressed OpenTheory/Dedukti file sizes and wall-clock execution timings on the OpenTheory standard library; those hardware measurements are empirical benchmarks outside formal proof scope.

## Source & Attribution

- **Title**: *A Qualitative Analysis of Kernel Extension for Higher Order Proof Checking*
- **Author(s)**: Shuai Wang
- **Copyright**: Copyright © 2024 Shuai Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20973 (`arXiv:2412.20973v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- `Mathlib.Combinatorics.Digraph.Basic`: `Digraph Connective` for the HOL Light and HOLALA connective dependency graphs.
- `Cslib.Foundations.Syntax.HasSubstitution`: `Cslib.HasSubstitution` instance on locally nameless HOL terms `HolTerm`.
- `Cslib.Foundations.Logic.InferenceSystem.Defs`: `Cslib.Logic.InferenceSystem` instances `HOLLightKernel` and `HOLALAKernel`, with full equivalence expressed via `Cslib.Logic.InferenceSystem.DerivableIn`.

## Module Overview

Entry point: `Papers/arxiv_2412_20973.lean` (re-exports all 11 submodules inside `namespace Papers.arxiv_2412_20973`).

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2412_20973/Syntax.lean` | Polymorphic HOL types (`HolType`), locally nameless terms (`HolTerm`), typing (`HolTerm.HasType`), substitution/instantiation, and Table 1 connective definitions (`holLightDef`, `holalaDef`). |
| `Papers/arxiv_2412_20973/Dependency.lean` | Mathlib `Digraph Connective` extraction of Figure 1 (`holLightDepGraph`, `holalaDepGraph`), acyclicity, exact longest-path depths, and strict edge/depth reductions (`11 < 14`, `2 < 4`). |
| `Papers/arxiv_2412_20973/Kernels.lean` | Explicit HOL Light (10 rules + 8 defs) and HOLALA (14 rules + 6 defs) derivation trees (`HOLLightDeriv`, `HOLALADeriv`), `Cslib.Logic.InferenceSystem` instances, exact step-size metrics, and well-typedness preservation. |
| `Papers/arxiv_2412_20973/Semantics.lean` | Standard set-theoretic HOL semantics (`StandardModel`, `Valid`), soundness and consistency of both kernels, and the Table 1 `∧` counterexample (`holalaAndDefLiteral_eq_imp`, `holalaAndDefLiteral_ne_and`). |
| `Papers/arxiv_2412_20973/IntensionalModel.lean` | Tagged-function non-extensional HOL model proving that `ETA_AX` is strictly necessary to recover HOL Light's definitions of `→` and `∀` in HOLALA (`holala_noEta_cannot_recover_defImp`, `holala_noEta_cannot_recover_defForall`). |
| `Papers/arxiv_2412_20973/Equivalence.lean` | Conservativity of HOLALA over HOL Light without `ETA_AX` (`holala_to_holLight`), extensional recovery of all four HOL Light definitions (`holala_recover_defImp`, `holala_recover_defForall`), reverse simulation (`holLight_to_holala`), full kernel equivalence (`holLight_equiv_holala`), and derived-rule step counts. |
| `Papers/arxiv_2412_20973/OverrideSemantics.lean` | Structural leaf-count invariants on `HOLLightDeriv` trees and parametric connective-override soundness (`holLight_sound_override`) on `StandardModel.canonical`. |
| `Papers/arxiv_2412_20973/ProofSize.lean` | Universal proof-size lower bounds over all HOL Light derivation trees for `MP`, `DISCH`, `GEN`, `SPEC`, and `DISJ1`, plus concrete `CONJ` (`27 < 46`) and `DISJ1` (`26 < 121`) comparisons. |
| `Papers/arxiv_2412_20973/DeduktiSyntax.lean` | Deep-embedded Holide/Dedukti $\lambda\Pi$-calculus Modulo term language (`DkTerm`), type/term translation (`transType`, `transTerm`) with left inverses (`decodeType`, `decodeTerm`), rewrite conversion (`DkConv`), typing preservation (`transTerm_hasType`), and reflection. |
| `Papers/arxiv_2412_20973/Dedukti.lean` | Dedukti proof terms (`DkProof`), proof checking (`DkHasProof`), constructive proof translation (`transDeriv`), typing preservation (`transDeriv_hasProof`), equivalence with HOLALA (`dkHasProof_equiv_holala`), semantic soundness (`dkHasProof_sound`), and consistency (`dkHasProof_consistent`). |
| `Papers/arxiv_2412_20973/DeduktiCounterexamples.lean` | Formal counterexamples to the literal unparenthesized Dedukti `GEN` and `DISCH` signatures (`literal_dedukti_gen_unsound`, `literal_dedukti_disch_inadequate`) and a joint non-degenerate non-vacuity witness (`joint_nonvacuity_witness`). |

## Mapping from Source Paper to Lean Declarations

| Source item (`arXiv:2412.20973`, `main.tex`) | Lean declaration(s) in `Papers.arxiv_2412_20973` |
| :--- | :--- |
| Polymorphic HOL grammar & typing (§2, `main.tex:1134-1149`) | `HolType`, `HolConst`, `ConstSig`, `HolTerm`, `HolTerm.HasType`, `HolTerm.HasType.unique`, `HolTerm.HasType.open0`, `HolTerm.HasType.substTerm`, `HolTerm.HasType.instTy` |
| Table 1 connective definitions (`tb:logicdefine`, `main.tex:1234-1254`) | `holLightTopDef`, `holalaTopDef`, `holLightAndDef`, `holalaAndDef`, `holLightImpDef`, `holLightForallDef`, `holExistsDef`, `holOrDef`, `holBotDef`, `holNotDef`, `holLightDef`, `holalaDef`, `holLightDef_wellTyped`, `holalaDef_wellTyped` |
| Figure 1 dependency graphs & depth reduction (`fg:logicdependency`, `main.tex:1165-1230, 1285, 1291`) | `holLightDepGraph`, `holalaDepGraph`, `holLightDepGraph_adj_iff`, `holalaDepGraph_adj_iff`, `holLightDepGraph_isAcyclic`, `holalaDepGraph_isAcyclic`, `holLightDepGraph_hasMaxDepth`, `holalaDepGraph_hasMaxDepth`, `holala_depDepth_le_holLight`, `holala_depDepth_lt_holLight`, `holLight_maxDepDepth`, `holala_maxDepDepth`, `holLight_edgeCount`, `holala_edgeCount`, `holala_edgeCount_lt_holLight` |
| Table 2 HOL Light primitive rules & HOLALA extension (§3, `main.tex:1260-1300`) | `HOLLightDeriv`, `HOLALADeriv`, `HOLLightKernel`, `HOLALAKernel`, `HOLLightDeriv.wellTyped`, `HOLALADeriv.wellTyped` |
| Soundness & consistency ("without the loss of reliability", `main.tex:1291`) | `StandardModel`, `Valid`, `holLight_sound`, `holala_sound`, `holLight_consistent`, `holala_consistent` |
| Conservativity of HOLALA over HOL Light without `ETA_AX` (`main.tex:1291`) | `holLight_mp`, `holLight_disch`, `holLight_gen`, `holLight_spec`, `holLight_defTop_holala`, `holLight_defAnd_holala`, `holala_to_holLight` |
| Recovery of HOL Light definitions with `ETA_AX` & full equivalence (`main.tex:1329`) | `holala_recover_defTop`, `holala_recover_defAnd`, `holala_recover_defImp`, `holala_recover_defForall`, `holLight_to_holala`, `holLight_equiv_holala` |
| Necessity of `ETA_AX` for recovering `→` and `∀` (`main.tex:1329`) | `holala_noEta_sound_intensional`, `holala_noEta_cannot_recover_defImp`, `holala_noEta_cannot_recover_defForall` |
| Proof-size reduction for primitive & derived rules (`CONJ`, `DISJ1`; `main.tex:1291`) | `holLight_sound_override`, `holLight_mp_size_lower_bound`, `holala_mp_size_eq_three`, `holLight_disch_size_lower_bound`, `holala_disch_size_eq_two`, `holLight_gen_size_lower_bound`, `holala_gen_size_eq_two`, `holLight_spec_size_lower_bound`, `holala_spec_size_eq_two`, `holLight_disj1_size_lower_bound`, `holala_conj_shorter_than_holLight`, `holala_disj1_shorter_than_holLight` |
| Extending Holide & Dedukti term translation (§4.1, `main.tex:1343-1356`) | `DkTerm`, `DkClassifier`, `DkConv`, `DkHasType`, `transType`, `transTerm`, `transTerm_imp`, `transTerm_forall`, `transTerm_forallApp`, `transTerm_impApp`, `transTerm_hasType`, `dkHasType_term_reflect` |
| Extending Holide & Dedukti proof checking (§4.1, `main.tex:1370-1406`) | `DkProof`, `DkHasProof`, `transDeriv`, `transDeriv_mp`, `transDeriv_disch`, `transDeriv_gen`, `transDeriv_spec`, `transDeriv_hasProof`, `dkHasProof_reflect`, `dkHasProof_equiv_holala`, `dkHasProof_sound`, `dkHasProof_consistent` |
| Joint non-vacuity witness across kernels, Dedukti & semantics | `arithSig`, `joint_nonvacuity_witness` |

## Formalization Notes

Three parenthesization discrepancies appear in the compiled LaTeX source of `arXiv:2412.20973`. In each case, the formalization proves a compiling counterexample to the literal formula under standard Lean axioms and uses the standard intended parenthesization for the downstream equivalence and proof-checking theorems:

1. **HOLALA conjunction definition in Table 1 (`tb:logicdefine`, `main.tex:1247`, `arXiv:2412.20973`)**:
   - *Source text*: $\lambda p q.\;(\forall x.\;(p \rightarrow ((q \rightarrow x) \rightarrow x)))$.
   - *Discrepancy*: Under standard right-associative implication, $p \rightarrow ((q \rightarrow x) \rightarrow x)$ is logically equivalent to $p \rightarrow q$ rather than $p \land q$ (for $p = \bot, q = \bot$, it evaluates to $\top$). This is proved semantically in `Papers.arxiv_2412_20973.holalaAndDefLiteral_eq_imp` and `Papers.arxiv_2412_20973.holalaAndDefLiteral_ne_and` (`Semantics.lean`).
   - *Repair used*: The standard impredicative encoding of conjunction $\lambda p q.\;\forall x.\;((p \rightarrow (q \rightarrow x)) \rightarrow x)$ (`holalaAndDef`), which preserves the exact connective set `{→, ∀}` of Figure 1 (`holalaAndDefLiteral_connectives_eq`) and satisfies all HOLALA soundness and equivalence theorems.

2. **Dedukti `GEN` constant type in Section 4.1 (`main.tex:1376`, `arXiv:2412.20973`)**:
   - *Source text*: $\Pi \alpha : \text{type}.\; \Pi p' : (\text{term}\,\alpha \rightarrow \text{term}\,\text{bool}).\; \Pi x : \text{term}\,\alpha.\; \text{proof}\,(p'\,x) \rightarrow \text{proof}(\text{forall}\;\lambda x.\,p'\,x)$.
   - *Discrepancy*: Beyond the minor omission of the type argument $\alpha$ in $\text{forall}\,\alpha\,(\lambda x.\,p'\,x)$, leaving $\Pi x : \text{term}\,\alpha.\;\text{proof}\,(p'\,x)$ unparenthesized binds $x$ outside the premise so that a proof of $p'\,u$ for any single witness $u$ suffices to infer $\forall x.\,p'\,x$. Instantiating $\alpha = \text{bool}$, $p' = \lambda x.\,x$, and $u = \top$ derives $\emptyset \vdash \text{proof}\,\bot$, proved in `Papers.arxiv_2412_20973.literal_dedukti_gen_unsound` (`DeduktiCounterexamples.lean`).
   - *Repair used*: The intended higher-order signature $\Pi \alpha : \text{type}.\; \Pi p' : (\text{term}\,\alpha \rightarrow \text{term}\,\text{bool}).\; (\Pi x : \text{term}\,\alpha.\;\text{proof}\,(p'\,x)) \rightarrow \text{proof}(\text{forall}\,\alpha\,(\lambda x.\,p'\,x))$, matching the translation rule $\text{GEN}\,|A|\,|c'|\,|\mathcal{D}'|$ with $\mathcal{D}' = \lambda x : \|A\|.\,|\mathcal{D}|$ at `main.tex:1401-1402`.

3. **Dedukti `DISCH` constant type and translation description in Section 4.1 (`main.tex:1374, 1404`, `arXiv:2412.20973`)**:
   - *Source text*: $\Pi p : \text{term}\,\text{bool}.\; \Pi q : \text{term}\,\text{bool}.\; \text{proof}\,p \rightarrow \text{proof}\,q \rightarrow \text{proof}(\text{imp}\,p\,q)$ (`main.tex:1374`), with `main.tex:1404` writing $\text{DISCH}\,|A|\,|B|\,|\mathcal{D}'|\,|\mathcal{D}|$ where $\mathcal{D}'$ proves $A$ and $\mathcal{D}$ proves $B$.
   - *Discrepancy*: Without parentheses around $(\text{proof}\,p \rightarrow \text{proof}\,q)$, the rule accepts separate proofs of $p$ and $q$ (behaving like conjunction introduction rather than implication introduction). Even inside the full extended Dedukti/HOLALA system with all 13 other primitive rules, all 6 HOLALA definitions, and `ETA_AX`, this literal rule cannot derive $\emptyset \vdash \text{proof}(\text{imp}\,p\,p)$ or $\emptyset \vdash \text{proof}(\text{imp}\,\bot\,\bot)$, proved in `Papers.arxiv_2412_20973.literal_dedukti_disch_inadequate` and `Papers.arxiv_2412_20973.literal_dedukti_disch_cannot_prove_bot_imp_bot` (`DeduktiCounterexamples.lean`).
   - *Repair used*: The intended higher-order signature $\Pi p : \text{term}\,\text{bool}.\; \Pi q : \text{term}\,\text{bool}.\; (\text{proof}\,p \rightarrow \text{proof}\,q) \rightarrow \text{proof}(\text{imp}\,p\,q)$ (`DkHasProof.dkDISCH`), verified to derive $\emptyset \vdash \text{proof}(\text{imp}\,|p|\,|p|)$ for every well-typed boolean $p$ (`repaired_dedukti_disch_derives_refl`) and to match `HOLALADeriv` exactly (`dkHasProof_equiv_holala`).
   - *(Minor prose note)*: At `main.tex:1405`, the prose for $\text{SPEC}$ says "$\mathcal{D}$ is a proof of $B$" where the rule's premise is a proof of $\forall x : A.\,t$; the formal rule `DkHasProof.dkSPEC` uses the exact signature at `main.tex:1378`.
