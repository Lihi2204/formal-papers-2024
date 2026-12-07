# A Tree Sampler for Bounded Context-Free Languages (`arXiv:2408.01849`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Breandan Considine, *A Tree Sampler for Bounded Context-Free
Languages* (`arXiv:2408.01849`, 2024), verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms.

The formalization builds on Mathlib's `ContextFreeGrammar` and `PMF` together with
`CslibFrontier`'s `ChomskyNormalFormGrammar` and CYK recognizer, proving all compiled definitions,
recognition theorems, shared parse-forest constructions, tree-counting identities, with-replacement
sampling guarantees (uniform and Bayes-conditioned PCFG), and without-replacement unranking and
modular-PRNG sampling theorems in `namespace Papers.arxiv_2408_01849`.

## Source & Attribution

- **Title**: *A Tree Sampler for Bounded Context-Free Languages*
- **Author(s)**: Breandan Considine
- **Copyright**: Copyright © 2024 Breandan Considine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01849 (`arXiv:2408.01849v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2408_01849/Defs.lean`: Porous strings (`Completes`, `completionSet`,
  `CompletesSlice`), bounded context-free languages (`bcfl`), CNF binary parse trees (`ForestSym`,
  `BTree`, `IsParseTree`, `exists_isParseTree_iff_derives`), shared parse forests (`ParseForest`,
  `treeCount`, `allTrees`, `IsDisjointForest`), algebraic type fixpoints (`listFixpointEquiv`,
  `RecForest`, `recForestEquiv`), the `𝕋₃` forest map algebra (`ForestMap`, `forestAdd`,
  `forestMul`, `forestInit`), and the paper's Dyck grammar example (`dyckCFG`, `dyckCNF`,
  `dyckCNF_language_eq_dyckCFG`).
- `Papers/arxiv_2408_01849/MatrixCYK.lean`: Section 1 linear-algebraic CYK recognizer over
  upper-triangular `(n + 1) × (n + 1)` matrices of nonterminal sets (`cykMul`, `cykMatAdd`,
  `cykMatMul`, `cykInit`, `cykFix`, `cykTopRight`), fixed-point uniqueness
  (`cykFix_unique_strictUpper`), and exact equivalence with CNF membership and
  `Cslib.Algorithms.Lean.CYK.cyk`.
- `Papers/arxiv_2408_01849/ParseForest.lean`: Section 2 parse-forest matrix closure over `𝕋₃`
  (`forestMatInit`, `forestMatStep`, `forestFix`, `bcflForest`), soundness, completeness,
  duplicate-freeness (`bcflForest_sound_and_complete`), exact yield width (`bcflForest_exact_width`),
  exact parse-tree counting (`bcflForest_card_eq_treeCount`), unambiguous all-holes word counting
  (`bcflForest_unambiguous_allHoles_card`), and the Catalan counterexample to naive accumulating
  iteration (`naiveForestIter_catalan_overcounts`).
- `Papers/arxiv_2408_01849/WithReplacement.lean`: Section 2.1 recursive Multinoulli tree sampler
  `Γ` (`sampleWithReplacement`), zero-rejection BCFL soundness and exact width
  (`sampleWithReplacement_bcfl_sound_and_exact_width`), full support under positive weights
  (`mem_support_sampleWithReplacement_iff`), exact uniform tree distribution under subtree-count
  weights (`sampleWithReplacement_countWeight_eq_uniform`), and exact Bayes-conditioned PCFG
  sampling under inside weights (`insideWeight_eq_sum_allTrees`,
  `sampleWithReplacement_pcfg_apply_of_mem`).
- `Papers/arxiv_2408_01849/WithoutReplacement.lean`: Section 2.2 repaired modular pairing /
  unranking bijection `φ` (`prefixCount`, `findBucket`, `findBucket_eq_sInf`, `decode`,
  `decode_eq_bucket_formula`, `decodeZMod`, `bcflTreeEquiv`, `bcflTreeEquivZMod`), equivalence of
  unranking and with-replacement uniform sampling (`uniform_map_decode_eq_sampleWithReplacement`),
  full-cycle modular PRNG enumeration (`modularCyclePerm`, `modularCyclePerm_one_fullCycle`,
  `decode_perm_bijective`, `decode_fullCycle_bijective`), exact uniform `k`-sampling without
  replacement (`uniform_without_replacement_k`), counterexamples to the literal modular pairing
  equations (`literal_pairing_residual_nonpos`, `literal_pairing_dyck_counterexample`), and an
  unconditional non-degenerate joint witness on `dyckCNF` (`dyckCNF_joint_nonvacuity`).

## Paper-to-Lean Result Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2408_01849` |
| :--- | :--- |
| §1 Dyck CFG & CNF example (`main.tex:538-544`) | `dyckCFG`, `dyckCNF`, `dyckCNF_language_eq_dyckCFG` |
| §1 Eq. (1) CYK set product `X ⊗ Z` (`main.tex:546-550`) | `cykMul`, `mem_cykMul_iff`, `cykMatAdd`, `cykMatMul` |
| §1 CYK matrix fixpoint `M⁰`, `M = M + M²`, `M_∞` (`main.tex:552-570`) | `cykInit`, `cykStep`, `cykFix`, `cykFix_eq_add_sq`, `cykFix_eq_init_add_sq`, `cykFix_unique_strictUpper` |
| §1 CYK recognition `[S ∈ Λ*_σ] ↔ [σ ∈ L(G)]` (`main.tex:571`) | `cykTopRight`, `mem_cykTopRight_iff`, `mem_cykTopRight_iff_cslib_cyk` |
| §1 Definition (Completion) `⊑`, `H(σ)`, `H(σ) ∩ L(G)` (`main.tex:573-575`) | `Completes`, `completionSet`, `bcfl`, `mem_bcfl_iff` |
| §2 Datatypes `𝕋₂`, `𝕋₃`, and leaf/hole initializer `Λ` (`main.tex:581-590`) | `ForestSym`, `BTree`, `IsParseTree`, `ParseForest`, `ForestMap`, `forestInit`, `forestInitHole_equiv_fold_alphabet` |
| §2 Forest semiring operators `⊕`, `⊗` on `𝕋₃` (`main.tex:592-605`) | `forestAdd`, `forestMul`, `forestAdd_isSome_iff`, `mem_children_forestAdd_iff`, `forestMul_isSome_iff`, `mem_children_forestMul_iff` |
| §2 Matrix parse-forest closure `M_∞`, `Λ*_σ ∘ S` (`main.tex:592-606, 645`) | `forestMatInit`, `forestMatStep`, `forestFix`, `bcflForest`, `forestFix_eq_init_add_sq`, `forestFix_eq_add_sq`, `bcflForest_isSome_iff`, `bcflForest_sound_and_complete`, `naiveForestIter_catalan_overcounts` |
| §2.1 With-replacement Multinoulli sampler `Γ` (`main.tex:617-624`) | `multinoulliPMF`, `sampleWithReplacement`, `mem_support_sampleWithReplacement_iff`, `sampleWithReplacement_countWeight_eq_uniform`, `insideWeight_eq_sum_allTrees`, `sampleWithReplacement_pcfg_apply_of_mem` |
| §2.1 Exact-width / zero-rejection property (`main.tex:635`) | `bcflForest_exact_width`, `sampleWithReplacement_bcfl_sound_and_exact_width` |
| §2.2 Type fixpoints `L(p) = 1 + p L(p)`, `P = Σ + V L(V² P²)` (`main.tex:642`) | `listFixpointEquiv`, `RecForest`, `recForestEquiv` |
| §2.2 Parse-forest cardinality `|T : 𝕋₂|` (`main.tex:692-700`) | `ParseForest.treeCount`, `ParseForest.allTrees_length`, `ParseForest.IsDisjointForest.card_toFinset`, `bcflForest_card_eq_treeCount` |
| §2.2 Modular pairing `φ : 𝕋₂ → ℤ_{|T|} → BTree` (`main.tex:702-716`) | `prefixCount`, `findBucket`, `findBucket_eq_sInf`, `decode`, `decode_eq_bucket_formula`, `decode_eq_allTrees_getElem`, `decodeZMod`, `bcflTreeEquiv`, `bcflTreeEquivZMod`, `literal_pairing_residual_nonpos`, `literal_pairing_dyck_counterexample` |
| §2.2 Full-cycle PRNG & uniform sampling without replacement (`main.tex:702, 733`) | `uniform_map_decode_eq_uniformOfFinset`, `uniform_map_decode_eq_sampleWithReplacement`, `modularCyclePerm`, `modularCyclePerm_one_fullCycle`, `decode_perm_bijective`, `decode_fullCycle_bijective`, `uniform_without_replacement_k` |
| §3 All-holes BCFL coincidence with Chomsky–Schützenberger word count (`main.tex:746`) | `bcfl_allHoles_eq`, `bcflForest_unambiguous_allHoles_card` |
| Joint non-vacuity witness on `dyckCNF` (`main.tex:542`) | `dyckCNF_joint_nonvacuity` |

## Formalization Notes

1. **Bucket offset and indexing in the modular pairing equation (`main.tex:708-711`, `arXiv:2408.01849`)**:
   In the displayed definition of the modular pairing function `φ` (`main.tex:708-711`), line 711
   references an unbound index `t` (`l, r = children[t]`, intended as `t = F⁻¹(i)`), and lines
   709–710 write `F⁻¹(u) = inf {x | u ≤ F(x)}` together with `q = i - F(F⁻¹(i))`. Whenever the set
   `{x | i ≤ F(x)}` is nonempty, its infimum `t` satisfies `i ≤ F(t)`, so the signed residual
   `(i : ℤ) - (F(t) : ℤ)` is always `≤ 0` (and truncated natural subtraction is identically `0`);
   see `Papers.arxiv_2408_01849.literal_pairing_residual_nonpos`. On the paper's own Dyck CNF
   grammar (`dyckCNF`, `main.tex:542`) with 6 holes (`|F| = 6`, three child buckets of sizes
   `[2, 2, 2]`), `Papers.arxiv_2408_01849.literal_pairing_dyck_counterexample` shows that under
   inclusive prefix sums `i = 0` yields `q = -2` and `i = 0, 2` collapse to bucket `0` with
   residual `0`, while under exclusive prefix sums `i = 1` yields `q = -1` and `i = 5` yields
   `t = 3 = children.length` (out of bounds).
   **Repair formalized**: Using exclusive prefix sums `F(k) = ∑_{j < k} |l_j|·|r_j|`
   (`prefixCount`), the strict bucket inverse `t = inf {x | i < F(x + 1)}` (`findBucket`,
   `findBucket_eq_sInf`), and offset `q = i - F(t) ∈ [0, |l_t|·|r_t|)` (`decode`,
   `decode_eq_bucket_formula`), we prove that `φ` is an exact bijection
   `Fin |F| ≃ BCFLTree G σ` (`bcflTreeEquiv`) and `ZMod |F| ≃ BCFLTree G σ`
   (`bcflTreeEquivZMod`), yielding all downstream uniform and without-replacement sampling results.

2. **Bottom-up / `M ↦ M⁰ ⊕ M²` closure vs. accumulating `M ↦ M ⊕ M²` over `𝕋₃` (`main.tex:552, 592, 645`, `arXiv:2408.01849`)**:
   In Section 1 (`main.tex:552`), iterating the accumulating map `M ↦ M + M²` over `2^V` converges
   to the exact unique strictly upper-triangular fixpoint (`cykFix_unique_strictUpper`). In
   Section 2 (`main.tex:592`), reinterpreting `⊕, ⊗` over `𝕋₃` and running the naive accumulating
   iteration `M ↦ M ⊕ M²` retains stale partial intermediate `𝕋₂` nodes from earlier steps
   alongside completed ones, causing duplicate trees and overcounting. Specifically,
   `Papers.arxiv_2408_01849.naiveForestIter_catalan_overcounts` proves that on the standard
   Catalan CNF grammar `S → S S | a` (`catalanCNF`) of length `5`, naive `M ↦ M ⊕ M²` produces a
   forest with `treeCount = 16` and duplicate parse trees (`¬ F_naive.IsDisjointForest`), rather
   than the exact Catalan count `C₄ = 14`.
   **Repair formalized**: Computing the forest bottom-up by span length—equivalently iterating the
   resetting recurrence `M ↦ M⁰ ⊕ M²` (`forestMatStep`, `forestFix`, matching `main.tex:645`
   *"construct `𝕋₂` from the bottom-up"*)—reaches an exact, duplicate-free fixpoint satisfying both
   `M_∞ = M⁰ ⊕ M_∞²` (`forestFix_eq_init_add_sq`) and `M_∞ = M_∞ ⊕ M_∞²` (`forestFix_eq_add_sq`),
   with exact count `14` on `catalanCNF` and exact tree bijection and counting in general
   (`bcflForest_sound_and_complete`, `bcflForest_card_eq_treeCount`).
