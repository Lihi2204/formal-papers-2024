# Fast Comparative Analysis of Merge Trees Using Locality Sensitive Hashing (`arXiv:2409.08519`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithmic correctness
theorems, complexity bounds, LSHability guarantees, and worked examples from Lyu, Sridharamurthy,
Phillips, and Wang, *"Fast Comparative Analysis of Merge Trees Using Locality Sensitive Hashing"*.

## Source & Attribution

- **Title**: *Fast Comparative Analysis of Merge Trees Using Locality Sensitive Hashing*
- **Author(s)**: Weiran Lyu, Raghavendra Sridharamurthy, Jeff M. Phillips, Bei Wang
- **Copyright**: Copyright © 2024 Weiran Lyu, Raghavendra Sridharamurthy, Jeff M. Phillips, Bei Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.08519 (`arXiv:2409.08519v1`); DOI: https://doi.org/10.1109/TVCG.2024.3456383
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Main Results

All declarations live in `namespace Papers.arxiv_2409_08519` across the six modules under
`Papers/arxiv_2409_08519/`.

### 1. `Papers/arxiv_2409_08519/LSH.lean` (Sections 3.2 & 4.3)
- **LSHability Conditions 1 & 2** (`main.tex:270-271`):
  - `lshDistance_triangle`: `1 - s(x, y)` satisfies the triangle inequality (via
    `Cslib.Probability.collisionProb_triangle`).
  - `dist_lshL1Embed` and `exists_l1_isometry_of_lsh`: explicit isometric embedding of
    `(X, 1 - s)` into Mathlib `PiLp 1`.
- **MinHash, Jaccard Distance, Multiset Jaccard, and Banding** (`main.tex:253-287, 447-450`):
  - Recalls Broder's theorem (`collisionProb_minHash`), locality sensitivity
    (`isLocalitySensitive_minHash`), and the banding S-curve (`orCollisionProb_andHash_minHash`,
    `exists_sCurve_gap`) from `CslibFrontier.Probability.LocalitySensitiveHash` and
    `CslibFrontier.Probability.LocalitySensitiveHash.MinHash`.
  - `jaccardDistance` pseudometric properties and `bagToFinset` / `multisetJaccard` (`jaccard_bagToFinset`,
    `multisetJaccard_triangle`, `collisionProb_minHash_bag`).
  - `sCurve_antitone_rows`, `sCurve_monotone_bands`, and `sCurve_fixed_budget_antitone` for
    banding parameter tradeoffs under fixed signature budget `k = r · b`.

### 2. `Papers/arxiv_2409_08519/MergeTree.lean` (Section 3.1)
- **Topological Merge Trees** (`main.tex:195-217`):
  - `TopologicalMergeTree` constructed as the quotient of sublevel-set connected components using
    `TauCeti.sublevelInclusion`, with induced `PartialOrder`, height function `height`,
    `height_mono`, `height_strictMono`, and non-degenerate witness
    `topologicalMergeTree_doubleWell_witness` on `f(x) = (x^2 - 1)^2`.
- **Combinatorial Labeled Merge Trees & Cophenetic Distance** (`main.tex:205-248`):
  - `LabeledTree`, `LabeledMergeTree`, lowest common ancestor `lcp` (`prefix_lcp_iff`,
    `lcp_ultrametric`), induced matrix `inducedMatrix` (`inducedMatrix_ultrametric`), and
    `L∞` / cophenetic distance `copheneticDist` (`d_I`) with pseudometric axioms and
    `labeledMergeTree_nonvacuity_witness`.

### 3. `Papers/arxiv_2409_08519/SubpathSignature.lean` (Section 4.1, Section 4.3, Appendix A Algs. 3–4)
- **Padded Subpath Signatures** (`main.tex:357-385`):
  - `padTree` (prepending `t - 1` dummy nodes), `subpathMultiset`, `subpathFinset`, exact
    cardinality `card_subpathMultiset`, uniform subpath length `length_mem_subpathMultiset` (even
    for single-node trees), and structural invariants (`size_eq_of_subpathMultiset_eq`,
    `allLabels_eq_of_subpathMultiset_eq`, `rootLabel_eq_of_subpathMultiset_eq`).
- **Modified DFS with `POP-PUSH(t, t - 1)`** (`main.tex:374-385, 940-982`):
  - `popPush`, `ssVisit` (Algorithm 3), `ssAlgorithm` (Algorithm 4), exact semantic equivalence
    `ssAlgorithm_eq_subpathMultiset`, and runtime step count `ssAlgorithmSteps_eq`
    (`= 3 n t + 2 (t - 1)`) and `ssAlgorithmSteps_le` (`≤ 5 n t`, proving `O(n t)` runtime).
- **Subpath Similarity `s_S` & Distance `d_S`** (`main.tex:333-334`):
  - `subpathSim`, `subpathDist`, `subpathBagSim`, `subpathBagDist`, triangle inequality, MinHash
    collision theorems (`collisionProb_minHash_subpathFinset`,
    `collisionProb_minHash_subpathMultiset`), and banded LSH S-curve
    (`orCollisionProb_banded_subpathFinset`, `isLocalitySensitive_subpathFinset`).

### 4. `Papers/arxiv_2409_08519/TreeEdit.lean` & `TreeEditBound.lean` (Section 3.3)
- **Unit-Cost Tree Edit Distance `d_E`** (`main.tex:218-223, 293-298`):
  - `FinRootedTree`, primitive edit operations (`relabel`, `subtreeMove`, `insertLeaf`,
    `insertNode` with Zhang-Shasha reparenting, `insertRoot`, `reindex`), reversible
    cost-accumulating `TreeEditReach`, unit-cost internal-node/root deletion theorems
    (`exists_delete_node`, `exists_delete_root`), `treeEditDist` (`d_E`) with pseudometric axioms
    (`treeEditDist_self`, `treeEditDist_comm`, `treeEditDist_triangle`),
    `treeEditDist_insertNode_eq_one`, and `treeEditDist_internalNode_witness`.
- **Xu et al. Theorem 2** (`main.tex:293-298`):
  - `treeEditDist_le_of_subpathMultiset_eq`: proves that if two rooted labeled trees `T₁, T₂`
    share the same padded length-`t` subpath multiset (`t > 1`), then
    `d_E(T₁, T₂) ≤ n - min(t - 1, height(T₁) + 1)` where `n = |T₁| = |T₂|`, together with
    non-degenerate witness `treeEditBound_nonvacuity_witness`.

### 5. `Papers/arxiv_2409_08519/RecursiveMinHash.lean` (Sections 3.4, 4.2, Appendices A & B)
- **Fixed-Width Bottom-Up RMH on Merge Trees** (`main.tex:305-315, 391-403`):
  - `closedMinHashArg` (linked directly to `Cslib.Probability.minHash` with Broder's theorem
    `collisionProb_closedMinHashArg_nonempty`), `qMinHashElem`, `reorganize`, `rmhFingerprintVec`,
    and `rmhFingerprint`.
  - `length_rmhFingerprint`: topology- and height-independent constant signature length `k = q²`.
  - `card_rmhRootSets_binary_le` / `card_rmhRootSets_binary_le_sq`: reorganized set size bound
    `≤ 2q + 1` (`≤ q²` for `q ≥ 3`) on binary trees.
  - `rmhFingerprint_of_treePerm` and `rmhSim_of_treePerm`: exact invariance under unordered rooted
    tree isomorphism `TreePerm`.
- **Exposed-Leaf Truncation Runtime Analysis** (`main.tex:414-419`):
  - `height_truncateLeaves` (height drops by `1` per round), `exposedLeafCount_le_min_pow_size`
    (`≤ min(2^L, n)` for binary trees), `rmh_runtime_sum_le`
    (`∑_{z=1}^L exposedLeafCount(T^{(z-1)}) q^4 ≤ ∑_{z=1}^L min(2^{L-z+1}, n) q^4 ≤ L n q^4`),
    and exact telescoping sum `rmh_total_exposed_leaves_eq` (`= n - 1`).
- **RMH LSH Similarity `s_R` & Distance `d_R`** (`main.tex:333-334`):
  - `rmhSim`, `rmhDist`, triangle inequality (`rmhDist_triangle`), `ℓ₁` isometry
    (`rmhDist_l1_isometry`), banding S-curve (`orCollisionProb_banded_rmh`), and locality
    sensitivity (`isLocalitySensitive_rmh`).
- **Appendix A Dimension Analysis & Appendix B Worked Example** (`main.tex:871-901, 984-1095`):
  - `alg1RmhDim_eq_pow`, `alg1RmhDim_two`, `sq_lt_alg1RmhDim`, `appendixB_h2_S3`,
    `appendixB_round1_exact`, `appendixB_printed_round2`, and `appendixB_corrected_fingerprint`.

## Upstream Dependencies Reused

- `CslibFrontier.Probability.LocalitySensitiveHash`: `Cslib.Probability.collisionProb`,
  `collisionProb_nonneg`, `collisionProb_le_one`, `collisionProb_self`, `collisionProb_comm`,
  `collisionProb_triangle`, `IsLocalitySensitive`, `andHash`, `collisionProb_andHash`,
  `orCollisionProb`, `orCollisionProb_andHash`, `sCurve`, `sCurve_mono`, `exists_sCurve_gap`.
- `CslibFrontier.Probability.LocalitySensitiveHash.MinHash`: `Cslib.Probability.jaccard`,
  `jaccard_comm`, `jaccard_self`, `jaccard_nonneg`, `jaccard_le_one`, `jaccard_eq_one_iff`,
  `jaccard_triangle`, `minHash`, `collisionProb_minHash`, `isLocalitySensitive_minHash`,
  `orCollisionProb_andHash_minHash`.
- `TauCeti.Topology.Order.Sublevel`: `TauCeti.sublevelInclusion`,
  `TauCeti.sublevelInclusion_eq_inclusion`.
- `Mathlib.Analysis.Normed.Lp.PiLp`: `PiLp 1`, `PiLp.dist_eq_of_L1`, `PiLp.toLp_apply`.

## Formalization Notes

1. **Appendix B Round-1 hash `h₂(S₃)` (`main.tex:1055`, `arXiv:2409.08519`)**:
   In Appendix B (`main.tex:991, 1020, 1051`), MinHash records the index of the first element of a
   set appearing in the permutation order. For `S₃ = {1, 4, 5}` and
   `π₂ = [4, 5, 3, 6, 8, 9, 10, 2, 1, 7]`, the first element of `S₃` occurring in `π₂` is `4`
   (position 1), whereas `main.tex:1055` lists `h₂(S₃) = 1` (position 9). The theorem
   `Papers.arxiv_2409_08519.appendixB_h2_S3` verifies `firstInOrder π₂ S₃ = some 4` and
   `firstInOrder π₂ S₃ ≠ some 1`, and `Papers.arxiv_2409_08519.appendixB_round1_exact` verifies
   all 12 Round-1 values (confirming the other 11 printed hashes verbatim). We also verify both
   that Round 2 applied to the printed reorganized sets `S₄, S₅ = {3, 5, 1}, S₆, S₇` matches
   `main.tex:1086-1094` verbatim (`Papers.arxiv_2409_08519.appendixB_printed_round2`), and that
   the corrected Round-1 output `S₅ = {3, 4, 5}` yields the end-to-end fingerprint
   `[3, 4, 3, 4, 3, 4, 3, 4, 1, 5, 1, 1, 1, 5, 1, 1]`
   (`Papers.arxiv_2409_08519.appendixB_corrected_fingerprint`).

2. **Appendix A Algorithm 1/2 per-level concatenation vs. Section 3.4 / 4.2 fixed-width RMH
   (`main.tex:307-313, 394-396, 871-937`, `arXiv:2409.08519`)**:
   Sections 3.4 and 4.2 reorganize intermediate `q`-MinHash vectors into `q` sets at each internal
   round and concatenate only at the root, yielding a topology- and height-independent fingerprint
   of constant length `k = q²` (`Papers.arxiv_2409_08519.length_rmhFingerprint`). By contrast, a
   literal reading of Appendix A Algorithm 1 (`L = dim(h^{(r-1)}_*)` with concatenation at every
   recursive level) yields dimension `q^r` at recursion depth `r`
   (`Papers.arxiv_2409_08519.alg1RmhDim_eq_pow`), which agrees with `q²` at `r = 2`
   (`Papers.arxiv_2409_08519.alg1RmhDim_two`, matching Appendix B) but strictly exceeds `q²`
   whenever `q ≥ 2` and `r ≥ 3` (`Papers.arxiv_2409_08519.sq_lt_alg1RmhDim`). Our main RMH
   formalization implements the fixed-width Section 3.4 / 4.2 construction, while also proving the
   exact `q^r` growth of literal Algorithm 1.

3. **RMH level-shared permutations and independent-copy S-curve (`main.tex:317, 910, 1084`,
   `arXiv:2409.08519`)**:
   Following the worked example in Appendix B (`main.tex:1084`), `rmhFingerprintVec q` reuses a
   single tuple of `q` random permutations `perms : Fin q → Equiv.Perm V` across recursive levels
   (whereas Appendix A Algorithm 2 writes per-level permutations `\{\sigma^{(r)}_k\}`). In
   addition, `orCollisionProb_banded_rmh` proves the exact LSH S-curve `1 - (1 - s_R^r)^b` by
   banding `r · b` independent `rmhFingerprintVec q` draws, whereas partitioning the `k = q²`
   entries of a single RMH fingerprint into `b` bands of `r = k/b` scalar coordinates (`main.tex:317`)
   yields correlated coordinates.

4. **Section 3.3 subpath-signature edit-distance bound for `t > height(T₁) + 1`
   (`main.tex:293-298`, `arXiv:2409_08519`)**:
   `Papers.arxiv_2409_08519.treeEditDist_le_of_subpathMultiset_eq` establishes the sharp bound
   `d_E(T₁, T₂) ≤ n - min(t - 1, height(T₁) + 1)` for all `t > 1` on padded length-`t` subpath
   multisets. When `t ≤ height(T₁) + 1`, this matches `n - t + 1` verbatim; when
   `t > height(T₁) + 1`, the longest root-to-leaf path of `height(T₁) + 1` real vertices is shared
   identically and preserved without moves, giving `n - (height(T₁) + 1)`.
