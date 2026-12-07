# Techniques for Authenticating Quantile Digests (`arXiv:2401.10118`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alessandro Scala, *Techniques for Authenticating Quantile Digests* (`arXiv:2401.10118`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Techniques for Authenticating Quantile Digests*
- **Author(s)**: Alessandro Scala
- **Copyright**: Copyright © 2024 Alessandro Scala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10118 (`arXiv:2401.10118v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Modules

All formal declarations live inside `namespace Papers.arxiv_2401_10118`, exported through [arxiv-2401.10118.lean](Papers/arxiv_2401_10118/):

- [Defs.lean](Papers/arxiv_2401_10118/Defs.lean): breadth-first (1-indexed) binary partition tree operations (`parent`, `leftChild`, `rightChild`, `sibling`, `InSubtree`), `QTree`, `QTree.nabla` (`def:nablaRelation`), `QTree.delta`, q-digest invariants (`QTree.SatisfiesProp1`, `QTree.SatisfiesProp2`, `QTree.IsQDigest`, `def:qdigest`), pointwise sum (`QTree.add`, `def:qsum`), local merge (`QTree.mergeAt`), construction invariant (`QTree.ConstructionInvariant`), Corollary 1 (`cor:constructionInvariantCorollary`), and a concrete inhabitation witness (`qdigest_nonempty_witness`).
- [Compression.lean](Papers/arxiv_2401_10118/Compression.lean): single-pass bottom-up `Compress` (`QTree.singlePassCompress`, `QTree.fromFrequencies`), Theorem 1 (`the:constructionInvariant`), Example 1 (merge failure and impossibility over all `k`), Algorithm 1 (`QTree.recursiveCompress`, `alg:recursiveCompress`), Theorem 2 (`the:recCompressionCorrectness`), the `O(σ²)` Master Theorem complexity proof via `CslibFrontier.Foundations.Data.Nat.MasterTheorem`, Algorithm 2 (`QTree.iterativeCompress`, `alg:iterativeCompress`), Theorem 3 (`the:iterCompressCorrectness`), termination via `QTree.depthPotential`, and iteration bounds.
- [SizeBound.lean](Papers/arxiv_2401_10118/SizeBound.lean): explicit counterexamples refuting `∑_{b ∈ Q} ∇_Q(b) ≤ 3n` (`fig:qdigestSummationBigger3n`) and Shrivastava et al.'s `< 3k` lemma (`fig:qdigestNumberNodesBigger3k`), Inequality `eq:newBound4n`, Theorem 4 (`the:sizeBound`, `|Q| ≤ 4k + 1` and sharp `|Q| ≤ 4k`), Corollary 2 (`|Q| ≤ 2k + 1` and sharp `|Q| ≤ 2k`), the `O(k log σ)` pass bound for `IterativeCompress` on `Q₁ + Q₂`, recompression (`subs:digestRecompression`), and cumulative digests (`sec:cumulativeDigests`).
- [Authentication.lean](Papers/arxiv_2401_10118/Authentication.lean): post-order traversal (`postOrder`), bucket ranges (`nodeMin`, `nodeMax`), exact quantile queries (`findQuantileNode`, `quantileQuery`), Whole Digest Authentication (`wdaVerify`, Section 4), abstract Key-Value Commitments (`KVC`, `def:kvc`), additive (`IsAdditiveKVC`) and explicit-key (`IsExplicitKeyKVC`) binding semantics (`Property 1`) with concrete canonical instances, and Algorithm 3 (`KVC.member`, `alg:membershipQuery`).
- [QuantileQueryAuth.lean](Papers/arxiv_2401_10118/QuantileQueryAuth.lean): Algorithms 4 (`aqq`, `alg:authenticatedQuantileQueryComplexity`) and 5 (`qqv`, `alg:verifyQuantileQueryComplexity`), insertion bounds, completeness under additive KVCs, Example 2 (`ex:authenticatedQQ`), omit-left attack demonstrations (`subsubs:aqqOmitLeft` and `KVC-Inc` analysis), full-tree explicit-key completeness and soundness (`aqqFull`, `qqvFull`), homomorphic KVC sum (Section 7.2), and left-subtree precomputation halving worst-case verifier insertions to `≤ σ` (Section 7.2.1).

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2401_10118.*`) |
| :--- | :--- |
| Definition 1 (`def:nablaRelation`, L208) | `QTree.nabla`, `QTree.nabla_eq_delta_parent` |
| Definition 2 (`def:qdigest`, L226) | `QTree.SatisfiesProp1`, `QTree.SatisfiesProp2`, `QTree.IsQDigest` |
| Definition 3 (`def:qsum`, L243) & Prop 1 preservation (L250–259) | `QTree.add`, `QTree.totalCount_add`, `QTree.satisfiesProp1_add` |
| Definition 4 (`def:qmerge`, L264) | `QTree.qMergeRec`, `QTree.qMergeIter` |
| Theorem 1 (`the:constructionInvariant`, L281) | `QTree.fromFrequencies_constructionInvariant`, `QTree.fromFrequencies_isQDigest` |
| Corollary 1 (`cor:constructionInvariantCorollary`, L292) | `QTree.constructionInvariant_parent_not_mem` |
| Example 1 (L303–365) | `example1_inputs_valid`, `example1_singlePass_violates_prop2`, `example1_not_isQDigest_forall_k`, `example1_fixed_by_new_algorithms` |
| Algorithm 1 (`alg:recursiveCompress`, L447) & Complexity (L468–475) | `QTree.recursiveCompress`, `QTree.recCompress_master_theorem`, `QTree.recursiveCompressCalls_le_sq` |
| Theorem 2 (`the:recCompressionCorrectness`, L482) | `QTree.recursiveCompress_satisfiesProp2`, `QTree.qMergeRec_isQDigest` |
| Algorithm 2 (`alg:iterativeCompress`, L525) & Complexity (L537–542) | `QTree.iterativeCompress`, `QTree.iterativeCompressSteps_le`, `QTree.iterativeCompressSteps_add_le_pow`, `QTree.iterativeCompressSteps_of_isLeafOnly` |
| Theorem 3 (`the:iterCompressCorrectness`, L545) | `QTree.iterativeCompress_satisfiesProp2`, `QTree.qMergeIter_isQDigest` |
| Refutation of Shrivastava et al. Lemma* (L563–626, Figs. `fig:qdigestSummationBigger3n` & `fig:qdigestNumberNodesBigger3k`) | `counterexampleSum3n_spec`, `exists_sum_nabla_gt_three_mul`, `counterexampleSize3k_spec`, `shrivastava_size_bound_false` |
| Theorem 4 (`the:sizeBound`, L630) | `QTree.sum_nabla_le_four_mul`, `QTree.size_le_four_mul_add_one`, `QTree.size_le_four_mul` |
| Corollary 2 (L668) | `QTree.size_le_two_mul_add_one_of_constructionInvariant`, `QTree.size_le_two_mul_of_constructionInvariant` |
| Section 4 Whole Digest Authentication (`sec:wda`, L679) | `wdaVerify`, `wdaVerify_complete`, `wdaVerify_sound` |
| Definition 5 (`def:kvc`, L703) & Property 1 (L719) | `KVC`, `IsAdditiveKVC`, `IsExplicitKeyKVC` |
| Algorithm 3 (`alg:membershipQuery`, L734) | `KVC.member`, `KVC.member_complete_explicit`, `KVC.member_sound_explicit` |
| Algorithm 4 (`alg:authenticatedQuantileQueryComplexity`, L759) & Algorithm 5 (`alg:verifyQuantileQueryComplexity`, L806) | `aqq`, `qqv`, `aqq_insertions_le_size`, `qqv_insertions_le`, `aqq_qqv_complete_additive` |
| Example 2 (`ex:authenticatedQQ`, L835–892) | `example2_authenticated_query_spec` |
| Omit-left attack (`subsubs:aqqOmitLeft`, L903–914) & Repaired full-tree protocol | `omit_left_attack_breaks_naive_qqv`, `omit_left_attack_breaks_additive_qqv`, `aqqFull_qqvFull_complete`, `aqqFull_qqvFull_sound` |
| Section 6.3 Cumulative Digests (`sec:cumulativeDigests`, L957) | `cumulativeDigestRec_isQDigest`, `cumulativeDigestIter_isQDigest` |
| Section 7.1.1 Recompression (`subs:digestRecompression`, L980) | `QTree.recompress_rec_isQDigest_of_le`, `QTree.recompress_iter_isQDigest_of_le`, `QTree.recompress_prop1_fails_of_gt` |
| Section 7.2 Homomorphic KVC Sum & Left-Subtree Speedup (L991–1016) | `additiveKVC_commit_add`, `leftSubtree_verification_insertions_le` |

## Formalization Notes

1. **Omit-left attack under increment-only KVCs (`KVC-Inc`) (`main.tex:800`, `main.tex:903-911`, `arXiv:2401.10118`)**:
   Section 5.2.1 (`main.tex:800`) proposes realizing `QQV`'s simultaneous membership and non-membership checks using an increment-only KVC (`KVC-Inc`) that treats unset keys as `0`, while `AQQ` (`main.tex:780-783`) inserts only non-empty buckets after the stopping bucket `b`. In any additive increment-only KVC where `Insert(P, (k, 0)) = P` (`IsAdditiveKVC.insert_zero`), inserting `(10, 0)` during `QQV` does not conflict with `(10, 4)` already placed into `P` by a malicious responder; consequently, the omit-left forgery on Example 2 (`m = 6 ≠ 4`) still passes full `QQV` (`Papers.arxiv_2401_10118.omit_left_attack_breaks_additive_qqv`). To recover unconditional soundness against omit-left and arbitrary forgeries, we also formalize the explicit-key full-tree variant (`aqqFull`, `qqvFull`) under `IsExplicitKeyKVC`, where unset keys are distinguished from explicitly committed zeros and duplicate key insertions fail; both completeness (`aqqFull_qqvFull_complete`) and unconditional soundness (`aqqFull_qqvFull_sound`) are proved.

2. **Boundary inequality at `q = 0` in Algorithm 5 (`QQV`) (`main.tex:821`, `main.tex:901`, `arXiv:2401.10118`)**:
   Algorithm 5 (`main.tex:821`) checks the strict inequality `count - cb[cb.length].cnt < qn`. At the extreme `q = 0` discussed in Section 5.2.2 (`main.tex:901`), the first bucket satisfies `count - last.cnt = 0` and `qn = 0`, so `0 < 0` evaluates to false and `qqv` rejects the honest `aqq` response (`Papers.arxiv_2401_10118.qqv_rejects_q_zero`). `qqvFull` handles this boundary cleanly via `(prev < target ∨ (target ≤ 0 ∧ prev = 0))`, yielding completeness for all `q ∈ [0, 1]`.

3. **Clerical details in Algorithm 5 and Example 2 (`main.tex:810-828`, `main.tex:886`, `arXiv:2401.10118`)**:
   - In Example 2 (`main.tex:886`), the second check is written as `count - b.max = 10 - 4 = 6 < 7.5 = qn`, whereas Algorithm 5 (`main.tex:821`) subtracts the last bucket's count (`b.cnt = 6`), giving `10 - 6 = 4 < 7.5 = qn`; both inequalities hold and Example 2 verifies as expected (`Papers.arxiv_2401_10118.example2_authenticated_query_spec`).
   - Algorithm 5 (`main.tex:810-828`) takes the answer `m` as input without explicitly asserting `m = cb[cb.length].max`; both `qqv` and `qqvFull` include this equality check so verified answers correspond to the verified stopping bucket.
