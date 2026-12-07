# Liquid Amortization: Proving Amortized Complexity with LiquidHaskell (Functional Pearl)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan van Brügge, *Liquid Amortization: Proving Amortized Complexity with
LiquidHaskell (Functional Pearl)* (`arXiv:2407.13671`, Haskell '24,
DOI: https://doi.org/10.1145/3677999.3678282), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Liquid Amortization: Proving Amortized Complexity with LiquidHaskell (Functional Pearl)*
- **Author(s)**: Jan van Brügge
- **Copyright**: Copyright © 2024 Jan van Brügge (`\copyrightyear{2024}`), retained under CC BY 4.0
- **Source**: https://arxiv.org/abs/2407.13671 (`arXiv:2407.13671v1`); DOI: https://doi.org/10.1145/3677999.3678282; *Proceedings of the 17th ACM SIGPLAN International Haskell Symposium (Haskell '24)*, September 6–7, 2024, Milan, Italy
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

Every mathematical statement, reflected functional data structure, timing function, length and
positivity refinement, amortized complexity theorem, and appendix definition in `arXiv:2407.13671`
is formalized in `namespace Papers.arxiv_2407_13671` under standard Lean axioms:

1. **Banker's and Physicist's Methods (§2–§3)**: Non-negative bank-account traces
   (`BankerTrace.sum_cost_le_sum_amortized`), the physicist's-method telescoping identity in
   Equation (1) (`physicist_telescoping_sum`) and cumulative actual-cost upper bound
   (`physicist_sum_cost_le`, `physicist_sum_cost_le_of_step_bound`), the embedding of potentials
   into bank accounts (`bankerTrace_of_physicist`), and the Section 3 refinement examples (`div'`,
   `listLength_nonneg`, `lengthP`).
2. **Stack with Multipop (§4)**: Purely functional `Stack` with `push`, `multipop`, stack-height
   potential `Stack.phi`, step costs `Stack.pushT` and `Stack.multipopT`, constant $\mathcal{O}(1)$
   amortized bounds `Stack.pushP` and `Stack.multipopP` ($\le 2$), exact list semantics
   (`take`/`drop`), linear single-operation worst case (`Stack.multipopT_self`), and an adaptive
   client certificate `multipopStack_amortized` via `Cslib.DataStructure.Amortized`.
3. **Binomial Heaps (§5 and Appendix A)**: Binomial trees and little-endian sparse-binary binomial
   forests built on `PaperLib.Data.Tree.BinomialHeap` (`Tree`, `mergeTree`, `Forest`, `Heap`,
   `insertTree`, `heapPhi`, `insertT`), constant amortized insertion `insertTreeP` ($\le 2$, with
   exact equality `insertTree_amortized_eq`), rank-$k$ cardinality $2^k$ (`binomialTree_rank_size`,
   Footnote 2), worst-case logarithmic insertion bound `insertT_worst_case_le_log`, the dependently
   rank- and binary-indexed correct-by-construction binomial heap of Appendix A (`IndexedDecrList`,
   `IndexedTree`, `mergeIndexedTree`, `Binary`, `bInc`, `IndexedForest`, `IndexedHeap`,
   `insertIndexed`, `insertIndexed_erasure`, `indexedHeap_size_eq`, `insertIndexedP`), and an
   adaptive client certificate `binomialHeap_amortized` preserving multiset elements, rank
   structure, and min-heap order.
4. **Claessen's 2-3 Finger Trees (§6 and Appendix B)**: Polymorphically recursive 2-3 finger trees
   built on `PaperLib.Data.Tree.FingerTree` (`Digit`, `Tuple`, `Seq`), left and right insertions
   `cons` and `snoc` with digit-danger potential `pot` and constant amortized bounds `consP` and
   `snocAmortized` ($\le 3$), 2-3 tuple partitioning `toTuples'` and `toTuples` with their exact
   piecewise length refinements (`toTuples'_length_spec`, `toTuples_length_bounds`), higher-order
   fold cost bounds `foldrTCons` and `foldlTSnoc` ($\le 3|as| + 1$), logarithmic helper lemmas
   `log2Mono` and `divCancel`, logarithmic amortized three-way gluing `glueAmortized` and binary
   concatenation `appendAmortized` ($\le \lfloor \log_2 \max(|q_1| + |q_2|, 2) \rfloor + 14$, plus
   the sharpened $\lfloor \log_2 \max(\min(|q_1|, |q_2|), 1) \rfloor + 14$ variants
   `glueAmortized_min` and `appendAmortized_min`), exact sequence-model preservation
   (`seqToList_ops`), linear multi-tree potential telescoping across mixed `nil`, `cons`, `snoc`,
   and `append` operations (`linearSeqOps_totalCost_le`), and an adaptive client deque certificate
   `fingerDeque_amortized`.

## Module Structure

| Module | Source section(s) | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2407_13671.lean` | Full paper | Public re-export umbrella |
| `Papers/arxiv_2407_13671/Amortized.lean` | §2 (`main.tex:125–150`), §3 (`main.tex:151–256`) | Banker's method, physicist's method, Eq. (1) (`eq:sum`), `div'`, `listLength_nonneg`, `lengthP` |
| `Papers/arxiv_2407_13671/Stack.lean` | §4 (`main.tex:258–368`) | `Stack`, `push`, `multipop`, `pushP`, `multipopP`, `multipopStack_amortized`, `stack_nonvacuity` |
| `Papers/arxiv_2407_13671/BinomialHeap.lean` | §5 (`main.tex:369–443`), App. A (`main.tex:825–876`) | `Tree`, `Heap`, `mergeTree`, `insertTree`, `insertTreeP`, `insertT_worst_case_le_log`, indexed `IndexedHeap`/`insertIndexed`/`insertIndexedP`, `binomialHeap_amortized`, `binomialHeap_nonvacuity` |
| `Papers/arxiv_2407_13671/FingerTree.lean` | §6 (`main.tex:445–798`), App. B (`main.tex:880–912`) | `Seq`, `Digit`, `Tuple`, `consP`, `snocAmortized`, `toTuples'_length_spec`, `foldrTCons`, `foldlTSnoc`, `log2Mono`, `divCancel`, `glueAmortized`, `appendAmortized`, `linearSeqOps_totalCost_le`, `fingerDeque_amortized`, `fingerTree_glue_nonvacuity` |
| `PaperLib/Data/Tree/BinomialHeap.lean` | Shared library | Textbook binomial trees, sparse-binary and rank-/binary-indexed binomial heaps, and amortized insertion |
| `PaperLib/Data/Tree/FingerTree.lean` | Shared library | Textbook polymorphically recursive 2-3 finger trees, list model, and amortized deque and concatenation bounds |

## Formalization Notes

All compiled statements, refinement bounds, and amortized complexity proofs in `arXiv:2407.13671`
hold without discrepancy.
