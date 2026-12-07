# Packed Acyclic Deterministic Finite Automata

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Packed Acyclic Deterministic Finite Automata* (`arXiv:2410.07602`) by
Hiroki Shibata, Masakazu Ishihata, and Shunsuke Inenaga.

All 17 compiled mathematical items in `main.tex` (Algorithms 1–2,
Properties 1–5, Lemmas 1–5, Theorems 1–2, and Corollaries 1–3) are formalized and proved
unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
together with concrete, non-degenerate witnesses covering the Figure 1/2 minimal ADFA, a 20-bit
Jacobson/Clark fully indexable dictionary, a 4-key weighted succinct biased BST, a packed DAWG,
and a branching-and-merging minimal ADFA family for Corollary 2.

## Source & Attribution

- **Title**: *Packed Acyclic Deterministic Finite Automata*
- **Author(s)**: Hiroki Shibata, Masakazu Ishihata, Shunsuke Inenaga
- **Copyright**: Copyright © 2024 Hiroki Shibata, Masakazu Ishihata, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07602 (`arXiv:2410.07602v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2410_07602` and are re-exported by
[`Papers/arxiv_2410_07602.lean`](Papers/arxiv_2410_07602/):

| Module | Contents |
| :--- | :--- |
| `ADFA.lean` | Partial `ADFA` structure, `Mathlib.Computability.DFA` embedding (`toDFA`), Algorithm 1 (`adfaSearch`), path counts `π(u, v)`, `π(r, v)`, `π(v, W)`, and Lemma 4 (`lemma4_bound_deg`) |
| `SymCPD.lean` | Symmetric centroid path decomposition (`symLabel`, `heavyEdges`, `lightEdges`), heavy-path vertex ordering (`heavyOrdering`), Properties 1–2, and Lemma 5 (`lemma5_bound_light`) |
| `FIDAsymptotics.lean` | Explicit two-level Jacobson/Clark parameter hierarchy and Property 5 (`property5_fid_space_isLittleO`) |
| `FID.lean` | Constructive `FID` (`FID.build`, `access`, `rank`, `select`), exact correctness, `O(1)` step bounds (`≤ 16`), and `n + o(n)` bit-space proof |
| `BiasedBST.lean` | Static weighted-median `BiasedBST` and Jacobson BFS `SuccinctBiasedBST`, Property 3 (operational and Catalan/binomial bounds), and Property 4 |
| `PADFA.lean` | `PackedString` and word-block `packedLCP` (`CslibFrontier` `List.lcpLen`), `PADFA` quadruple `(T, B, ℬ, D)`, and Algorithm 2 (`PADFA.search`, `PADFA.searchExact`) exact correctness |
| `PADFABounds.lean` | Lemmas 1–3, Theorem 1, Corollary 1, Theorem 2, and Corollary 2 |
| `PackedDAWG.lean` | Laminar `endpos` minimal DAWG (`minDAWG`), `packedDAWG` exact substring matching, and Corollary 3 |
| `Witnesses.lean` | Non-degenerate joint-hypothesis witnesses for Figure 1/2 (`fig1ADFA`), `FID`, `SuccinctBiasedBST`, `packedDAWG`, and Corollary 2 (`branchPathADFA`) |

## Upstream Declarations Reused

- **`Mathlib.Computability.DFA`**: `DFA`, `DFA.evalFrom`, `DFA.accepts`, `DFA.acceptsFrom`,
  `DFA.mem_accepts`, `DFA.mem_acceptsFrom` (via `ADFA.toDFA`).
- **`CslibFrontier.Foundations.Data.List.CommonPrefix`**: `List.lcpLen`, `List.le_lcpLen_iff`,
  `List.lcpLen_eq_add_lcpLen_drop`, `List.lcpLen_le_length_right`, `List.lcpLen_nil_left` (via
  `packedLCP_eq_lcpLen`).
- **`Mathlib.Combinatorics.Enumerative.Catalan.Basic`** and
  **`TauCeti.Combinatorics.Enumerative.Catalan`**: `catalan`, `catalan_zero`, `catalan_one`,
  `Nat.add_two_mul_catalan_succ` (in `property3_info_theoretic_bound`).
- **`Mathlib.Analysis.Asymptotics.Defs`** / **`Lemmas`**,
  **`Mathlib.Analysis.SpecialFunctions.Log.Base`**, **`Mathlib.Data.Nat.Log`**: `=o[Filter.atTop]`,
  `Real.logb`, `Nat.log`, `Nat.clog`.

## Source-to-Lean Mapping (All 17 Compiled Items)

All citations refer to `main.tex` (`arXiv:2410.07602`).

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2410_07602` |
| :--- | :--- |
| **Algorithm 1** (`alg:ADFA-search`, L399–410) | `ADFA.adfaSearch`, `ADFA.adfaSearch_eq_true_iff` |
| **Property 1** (L480–482) | `ADFA.heavy_out_unique`, `ADFA.heavy_in_unique`, `ADFA.property1_heavy_disjoint_paths` |
| **Property 2** (`prop:SymCPD_lightedge`, L484–486) | `ADFA.property2_SymCPD_lightedge`, `ADFA.property2_SymCPD_lightedge_real` |
| **Property 3** (`pro:bst_space`, L500–502) | `property3_bst_space_bound`, `property3_bst_overhead_isLittleO`, `property3_bst_space_linear`, `property3_info_theoretic_bound` |
| **Property 4** (`pro:bst_time`, L504–506) | `property4_bst_time_mem`, `property4_bst_time_notMem`, `property4_bst_time_mem_real`, `property4_bst_time_notMem_real` |
| **Property 5** (`pro:fid`, L520–523) | `FID.access_build`, `FID.rank_build`, `FID.select_build`, `FID.rankSteps_le`, `FID.selectSteps_le`, `FID.totalBits_build_le`, `property5_fid_space_isLittleO` |
| **Algorithm 2** (`alg:PADFA-search`, L610–630) | `PADFA.search`, `PADFA.searchExact`, `PADFA.search_build_matched_iff`, `PADFA.search_build_endSym_accepts_iff`, `PADFA.searchExact_build_accepts_iff` |
| **Lemma 1** (`lem:PADFA:iterations`, L647–649) | `lemma1_iterations` |
| **Lemma 2** (`lem:PADFA:traversing_heavy`, L661–663) | `lemma2_traversing_heavy`, `lemma2_traversing_heavy_real` |
| **Lemma 3** (`lem:PADFA:traversing_light`, L679–681) | `lemma3_traversing_light`, `lemma3_traversing_light_real` |
| **Lemma 4** (`lem:PADFA:bound_deg`, L722–724) | `ADFA.lemma4_bound_deg` |
| **Lemma 5** (`lem:PADFA:bound_light`, L743–745) | `ADFA.lemma5_bound_light` |
| **Theorem 1** (`thm:PADFA:Time`, L258–261) | `theorem1_padfa_time`, `theorem1_padfa_time_real` |
| **Theorem 2** (`thm:PADFA:Space`, L263–266) | `theorem2_padfa_space` |
| **Corollary 1** (`cor:optimal_time`, L272–275) | `corollary1_optimal_time`, `corollary1_optimal_time_real` |
| **Corollary 2** (`cor:space_when_k_small`, L280–283) | `corollary2_space_when_k_small` |
| **Corollary 3** (`cor:packed_dawg`, L299–302, L784–792) | `minDAWG`, `packedDAWG`, `packedDAWG_substring_iff`, `corollary3_packed_dawg_space`, `corollary3_packed_dawg_time`, `corollary3_packed_dawg_time_real`, `corollary3_packed_dawg_optimal_time` |

## Design & Modeling Notes

- **Constructive data structures and explicit Word-RAM accounting**: Rather than postulating
  black-box FID or biased-BST complexities, `FID.lean` builds an explicit two-level Jacobson
  `rank` + Clark sparse/dense `select` structure with explicit bit-width accounting (`totalBits`)
  and constant operation counts (`≤ 16`), and `BiasedBST.lean` builds an explicit weighted-median
  BST serialized via Jacobson's 2-bit-per-node BFS encoding backed by `FID.build`. Similarly,
  `PADFA.totalBits` explicitly accounts for offset directories indexing the variable-length BSTs
  and destination arrays.
- **Property 3 space forms**: `BiasedBST.lean` establishes both the operational bound
  `(2 + ⌈log₂ σ⌉)|C| + o(|C|)` (`O(|C| log σ)`) matching the `⌈log₂ σ⌉`-bit character encoding
  used in Section 2.1 and Theorem 2 (`main.tex:386, 762`), and the exact information-theoretic
  bound `⌈log₂(C_s · C(σ, s))⌉ ≤ (2 + ⌊log₂ σ⌋)s` (`property3_info_theoretic_bound`).
- **Algorithm 2 entrypoints**: `PADFA.search` faithfully implements lines 1–13 of Algorithm 2
  (`main.tex:610–630`, using the current pattern index `ℓ` for `P[ℓ..m]`, matching the prose at
  `main.tex:602`), returning `true` iff `P` labels a path from `r`; this directly decides exact
  membership for `$`-terminated queries (`PADFA.search_build_endSym_accepts_iff`) and exact
  substring matching on `packedDAWG` (`packedDAWG_substring_iff`). For arbitrary queries without a
  trailing `$`, `PADFA.searchExact` additionally checks the sink condition `(T[v] = #) ∧ (B[v] = 0)`
  (`main.tex:626–628`, proved in `PADFA.searchExact_build_accepts_iff`).
- **Lemma 4 in-degree bound**: `ADFA.lemma4_bound_deg` proves both `d_o(V_{o,2}) ≤ 2k` and
  `d_i(V_{i,2}) ≤ 2k` unconditionally for every well-formed `$`-terminated ADFA (hence every
  minADFA) via the topological source-peeling inequality `ADFA.sum_sources_outPathCount_add_card_ge`
  (`∑_{s ∈ R} π(s, W) + |V| ≥ |E| + |R| + |W|`).
