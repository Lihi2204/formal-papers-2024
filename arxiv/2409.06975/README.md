# Repetitive Finite Automata With Translucent Letters

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization of František Mráz and Friedrich Otto,
*Repetitive Finite Automata With Translucent Letters* (`arXiv:2409.06975`, DOI
`10.4204/EPTCS.407.11`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorem axioms.

Every compiled definition, example, lemma, proposition, theorem, and corollary in
`main.tex` (all 24 numbered items, including the known hierarchy and
incomparability relations of Theorem 9 and the `O(n · log n)` logarithmic-cost Cook–Reckhow RAM
membership algorithm of Corollary 24) is formalized and proved inside
`namespace Papers.arxiv_2409_06975`.

## Source & Attribution

- **Title**: *Repetitive Finite Automata With Translucent Letters*
- **Author(s)**: František Mráz, Friedrich Otto
- **Copyright**: Copyright © 2024 František Mráz, Friedrich Otto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06975 (`arXiv:2409.06975v1`); DOI: https://doi.org/10.4204/EPTCS.407.11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical upstream libraries without duplicating standard
definitions:

- **Mathlib**: `Language`, `Language.IsRegular`, `Language.reverse`, `Language.map`, `KStar.kstar`,
  `DFA`, `NFA`, `Asymptotics.IsBigO`, `Real.log`, `Relation.ReflTransGen`, `Fintype`, `Finset`.
- **Cslib**: `Cslib.URM.Regs` (register machine memory model).
- **CslibFrontier**: `Cslib.RAM.Program`, `Cslib.RAM.Instr`, `Cslib.RAM.logCost`,
  `Cslib.RAM.bitLength`, `Cslib.RAM.HaltsWithResultInTime`, `Cslib.RAM.Input.encode`, and
  `Cslib.RAM.Input.prepare` (Cook–Reckhow logarithmic-cost RAM model for Corollary 24).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2409_06975.lean` | Top-level umbrella re-exporting all 15 submodules. |
| `Papers/arxiv_2409_06975/Defs.lean` | All five automaton models (`NFAwtl`/`DFAwtl`, `RNFAwtl`/`RDFAwtl`, `NRNRNFAwtl`/`nr-nr-DFAwtl`, `NRNFAwtl`/`nr-DFAwtl`, `NROWJFA`/`ROWJFA`), operational semantics, determinism, state reindexing, and language classes. |
| `Papers/arxiv_2409_06975/LanguageOps.lean` | Letter equivalence, commutative closure, word and language shuffle, subalphabet projections, disjoint shuffle, and Kleene plus. |
| `Papers/arxiv_2409_06975/BasicConstructions.lean` | Proposition 3, Example 4 (`A_{∨,c}` and `L_{∨,c}`), Theorem 6 (`L(nr-nr-NFAwtl) = L(nr-nr-DFAwtl) = REG`), and Lemma 11 (`RNFAwtl → nr-NFAwtl`). |
| `Papers/arxiv_2409_06975/NormalForm.lean` | Lemma 13 (terminating & complete-deletion normal form for `RNFAwtl`/`RDFAwtl`), Theorem 14 (`L(RNFAwtl) = L(NFAwtl)`), and simulation of `(N)ROWJFA` by `nr-(N/D)FAwtl`. |
| `Papers/arxiv_2409_06975/WitnessLanguages.lean` | Witness languages `L_=`, `L_{2=}`, `L_∨`, `L_2`, `L_row`, `L_dfa` and their accepting automata. |
| `Papers/arxiv_2409_06975/ClosureWitnesses.lean` | Witness languages `L_≥`, `L_c`, `L_c^R`, `L_= ∪ L'_{2=}` and their accepting `DFAwtl`s. |
| `Papers/arxiv_2409_06975/Separations.lean` | Lemma 10 (`L_{∨,c} ∉ L(DFAwtl)`) and general `NFAwtl`/`NROWJFA` separation lower bounds. |
| `Papers/arxiv_2409_06975/Hierarchy.lean` | Proof of `L_∨ ∉ L(nr-DFAwtl)`, Theorem 9 (parts (a)–(e) and incomparabilities), and Corollaries 12, 15, and 16. |
| `Papers/arxiv_2409_06975/ClosurePositive.lean` | Proposition 18 (complementation), Lemma 19 (first-letter reading normal form), and Corollary 20 (single-word left quotient). |
| `Papers/arxiv_2409_06975/DisjointShuffle.lean` | Proposition 23 (closure of `L(RDFAwtl)` under disjoint shuffle, in both subalphabet and sum-type formulations). |
| `Papers/arxiv_2409_06975/ClosureNegative.lean` | Corollary 17 (non-closure under union, regular intersection, alphabetic morphisms, commutative closure) and Lemma 21(a)–(b). |
| `Papers/arxiv_2409_06975/ClosureProduct.lean` | Lemma 21(c) (`L_= ⊔ L_{2=} ∉ L(RDFAwtl)`) and Corollary 22 (non-closure under reversal, disjoint product, Kleene plus, Kleene star, shuffle). |
| `Papers/arxiv_2409_06975/MembershipQueue.lean` | Abstract `k`-queue position lists and `dropCounts` simulation lemmas for Nagy–Kovács `RDFAwtl` membership. |
| `Papers/arxiv_2409_06975/MembershipRAM.lean` | Compiled Cook–Reckhow RAM program (`DetAuto.compile`), register-bound invariant (`DetAuto.SimInv`), and exact logarithmic-cost step bounds. |
| `Papers/arxiv_2409_06975/Membership.lean` | Corollary 24 (`O(n · log n)` logarithmic-cost RAM membership for `RDFAwtl`). |

## Coverage Table

All declarations below reside in `namespace Papers.arxiv_2409_06975`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`DefNFAwtl1`, L309–329) | `NFAwtl`, `NFAwtl.IsDeterministic`, `NFAwtl.Step`, `NFAwtl.Steps`, `NFAwtl.language`, `IsNFAwtlLang`, `IsDFAwtlLang` | `Defs.lean` |
| Definition 2 (`DefRNFAwtl`, L365–400) | `EndAction`, `RNFAwtl`, `RNFAwtl.IsDeterministic`, `RNFAwtl.Step`, `RNFAwtl.Steps`, `RNFAwtl.language`, `IsRNFAwtlLang`, `IsRDFAwtlLang` | `Defs.lean` |
| Proposition 3 (`PropNFAinRNFA`, L406–409) | `NFAwtl.toRNFAwtl`, `isDFAwtlLang_subset_isRDFAwtlLang`, `isNFAwtlLang_subset_isRNFAwtlLang` | `BasicConstructions.lean` |
| Example 4 (`ExLveec`, L414–477) | `langLveec`, `exRDFAwtl`, `exRDFAwtl_isDeterministic`, `exRDFAwtl_language`, `isRDFAwtlLang_langLveec`, `exRDFAwtl_accepts_aabbcba`, `exRDFAwtl_accepts_bbaabb` | `BasicConstructions.lean` |
| Definition 5 (`DefNonret`, L482–522) | `NRConfig`, `NRNRNFAwtl`, `NRNRNFAwtl.IsDeterministic`, `NRNRNFAwtl.Step`, `NRNRNFAwtl.Steps`, `NRNRNFAwtl.language`, `IsNRNRNFAwtlLang`, `IsNRNRDFAwtlLang` | `Defs.lean` |
| Theorem 6 (`ThmNrNFAwtl`, L527–530) | `NRNRNFAwtl.toNFA`, `NRNRNFAwtl.toNFA_accepts`, `NRNRNFAwtl.toDFA`, `NRNRNFAwtl.toDFA_accepts`, `isNRNRNFAwtlLang_iff_isRegular`, `isNRNRDFAwtlLang_iff_isRegular` | `BasicConstructions.lean` |
| Definition 7 (`DefnrDFAwtl`, L550–561) | `NRNFAwtl`, `NRNFAwtl.IsDeterministic`, `NRNFAwtl.Step`, `NRNFAwtl.Steps`, `NRNFAwtl.language`, `IsNRNFAwtlLang`, `IsNRDFAwtlLang` | `Defs.lean` |
| Definition 8 (`DefNROWJFA`, L570–594) | `NROWJFA`, `NROWJFA.readable`, `NROWJFA.IsDeterministic`, `NROWJFA.Step`, `NROWJFA.Steps`, `NROWJFA.language`, `IsNROWJFALang`, `IsROWJFALang` | `Defs.lean` |
| Theorem 9 (`ThmnrNFA`, L603–615) | `thm_nrNFA_hierarchy`, `thm_nrNFA_incomparabilities` | `Hierarchy.lean` |
| Lemma 10 (`LemLveec`, L626–628) | `not_isDFAwtlLang_langLveec`, `isDFAwtlLang_ssubset_isRDFAwtlLang` | `Separations.lean` |
| Lemma 11 (`LemRDFAinnrDFA`, L709–712) | `RNFAwtl.toNRNFAwtl`, `RNFAwtl.toNRNFAwtl_isDeterministic`, `RNFAwtl.toNRNFAwtl_language`, `isRNFAwtlLang_subset_isNRNFAwtlLang`, `isRDFAwtlLang_subset_isNRDFAwtlLang` | `BasicConstructions.lean` |
| Corollary 12 (`CorLvee`, L770–772) | `cor_lvee_not_subset_rdFAwtl`, `isRDFAwtlLang_ssubset_isNFAwtlLang` | `Hierarchy.lean` |
| Lemma 13 (`LemNFnrNFAwtl`, L816–821) | `RNFAwtl.IsTerminating`, `RNFAwtl.AcceptsOnlyOnEmpty`, `RNFAwtl.toNoInf`, `RNFAwtl.toCompleteDelete`, `RNFAwtl.toNormalForm`, `RNFAwtl.exists_normalForm` | `NormalForm.lean` |
| Theorem 14 (`ThmRNFAwtl`, L825–827) | `RNFAwtl.toNFAwtl`, `RNFAwtl.toNFAwtl_language`, `isRNFAwtlLang_iff_isNFAwtlLang` | `NormalForm.lean` |
| Corollary 15 (`CorRDFAinnrDFA`, L896–898) | `cor_rdFA_ssubset_nrDFA` | `Hierarchy.lean` |
| Corollary 16 (`CorRDFAvsROWJFA`, L905–908) | `cor_rdFA_incomparable_rowjfa` | `Hierarchy.lean` |
| Corollary 17 (`CorUnion`, L987–992) | `cor_union_nonclosure` | `ClosureNegative.lean` |
| Proposition 18 (`PropClosCompl`, L996–998) | `isRDFAwtlLang_compl` | `ClosurePositive.lean` |
| Lemma 19 (`LemFirstLetter`, L1048–1051) | `RNFAwtl.exists_readFirst` | `ClosurePositive.lean` |
| Corollary 20 (`CorClosureLeftQuotient`, L1115–1118) | `isRDFAwtlLang_leftQuotient_singleton`, `isRDFAwtlLang_leftQuotient` | `ClosurePositive.lean` |
| Lemma 21 (`LemLc`, L1122–1129) | `not_isRDFAwtlLang_langLc`, `not_isRDFAwtlLang_kleenePlus_langLcRev`, `not_isRDFAwtlLang_kstar_langLcRev` (`ClosureNegative.lean`); `not_isRDFAwtlLang_langBand` (`ClosureProduct.lean`) | `ClosureNegative.lean`, `ClosureProduct.lean` |
| Corollary 22 (`CorProduct`, L1233–1237) | `cor_product_nonclosure` | `ClosureProduct.lean` |
| Proposition 23 (`PropDisjShuffle`, L1253–1255) | `isRDFAwtlLang_langShuffle_of_disjoint`, `isRDFAwtlLang_disjointShuffle` | `DisjointShuffle.lean` |
| Corollary 24 (`CorMembership`, L1302–1305) | `cor_membership_ram_logCost`, `isBigO_mul_bitLength_mul_log`, `cor_membership_ram_O_n_log_n`, `cor_membership_isRDFAwtlLang` | `Membership.lean` |
