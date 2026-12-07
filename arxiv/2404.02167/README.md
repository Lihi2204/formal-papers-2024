# A Remark on Conditional Entropy (`arXiv:2404.02167v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adam Wang, *A remark on conditional entropy*.

## Source & Attribution

- **Title**: A remark on conditional entropy
- **Author**: Adam Wang
- **Copyright**: Copyright © 2024 Adam Wang (retained under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2404.02167](https://arxiv.org/abs/2404.02167)
  (`arXiv:2404.02167v1`, submitted 2024-03-26); staged LaTeX source in
  `diren.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal text at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The licensed material is provided as-is and without warranties, as
  stated in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2404_02167/` and
  `Papers/arxiv_2404_02167.lean`, together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint: mathematical definitions, lemmas,
  theorems, and proofs have been translated into Lean 4 and augmented with finite-alphabet
  witness and sharpness constructions. No endorsement by or affiliation with the original author
  or copyright holders is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration in `Papers.arxiv_2404_02167` is proved unconditionally under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no external
  `megatheorem`s, and no open-conjecture hypotheses.
- **Carriers and hypotheses**: Finite alphabets `X : Type*` (`[Fintype X]`), length-`N` sequences
  `S : Fin N → X`, finite probability distributions (`ProbabilityTheory.IsProbDist`), and
  stationary $n$-context processes `(pCond, pMarg)` satisfying `IsStationaryContext pCond pMarg`
  with strictly positive joint probability on every $(n + 1)$-window of `S` (making the
  logarithms in $H_p(S)$, $H_{\hat{p}}(\hat{S})$, and $\log p(\vec{x}_f) - \log p(\vec{x}_l)$
  well-defined without relying on totalized zero defaults).
- **Main results formalized**:
  - Exact time-reversal conditional entropy difference
    $H_p(S) - H_{\hat{p}}(\hat{S}) = \log p(\vec{x}_f) - \log p(\vec{x}_l) \le C$, where
    $C = \max_{u : p(u) > 0} (-\log p(u))$ depends only on the process marginal `pMarg`.
  - Non-asymptotic $C / N$ bound and asymptotic `Asymptotics.IsBigO Filter.atTop` (`O(1/N)`) bound
    on the length-normalized difference $\frac{1}{N}(H_p(S) - H_{\hat{p}}(\hat{S}))$.
  - General two-model cross-entropy identity and symmetric cross-entropy theorem for forward and
    backward models $(M, \hat{M})$ satisfying
    $M(w_n \mid w_0 \cdots w_{n-1}) p(w_0 \cdots w_{n-1}) =
    \hat{M}(w_0 \mid w_n \cdots w_1) \hat{p}(w_n \cdots w_1)$.
- **Formalization notes**: None (see `## Formalization Notes`).

## Section-to-Module Map

Top-level umbrella: [`Papers/arxiv_2404_02167.lean`](Papers/arxiv_2404_02167/)
(`namespace InformationTheory.SequenceEntropy`).

| Module | Source section (`diren.tex`) | Main declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2404_02167/Defs.lean) | Section 1 setup & notation (lines 40–88) | `revSeq`, `revSeqEquiv`, `revSeq_eq_revPrefix`, `seqWindow`, `firstTuple`, `lastTuple`, `tupleCount`, `prefixTupleCount`, `sum_tupleCount_snoc`, `prefixTupleCount_add_ite_eq_tupleCount`, `sum_prefixTupleCount_sub_revSeq`, `jointDist`, `IsStationaryContext`, `revMarginal`, `revCondDist`, `seqCondEntropy`, `avgSeqCondEntropy`, `processEntropyBound`, `markovEntropyRate_finOne_eq` |
| [`ConditionalEntropy.lean`](Papers/arxiv_2404_02167/ConditionalEntropy.lean) | Section 1 main theorem, proof, $O(1/N)$ rate & two-model cross-entropy (lines 48–136) | `revCondDist_eq_bayes`, `seqCondEntropy_eq_joint_add_prefix`, `rev_joint_log_sum_eq`, `prefix_log_sum_sub_revSeq`, `seqCondEntropy_sub_revSeq`, `seqCondEntropy_sub_revSeq_of_le`, `seqCondEntropy_sub_revSeq_le`, `abs_seqCondEntropy_sub_revSeq_le`, `exists_seqCondEntropy_sub_revSeq_bound`, `abs_avgSeqCondEntropy_sub_revSeq_le`, `isBigO_avgSeqCondEntropy_sub_revSeq`, `seqCondEntropy_twoModel_sub_revSeq_eq`, `seqCondEntropy_twoModel_sub_revSeq_of_symm`, `seqCondEntropy_twoModel_sub_revSeq_le_of_symm`, `abs_avgSeqCondEntropy_twoModel_sub_revSeq_le`, `isBigO_avgSeqCondEntropy_twoModel_sub_revSeq`, `seqCondEntropy_sub_revSeq_from_twoModel` |
| [`Witnesses.lean`](Papers/arxiv_2404_02167/Witnesses.lean) | Intended-domain witnesses & sharpness counterexamples | `witness_asymTwo_entropy_sub`, `witness_asymTwo_entropy_ne`, `witness_asymTwo_bound`, `revCondDist_cycleThree_ne`, `witness_cycleThree_nonreversible_eq`, `orderTwoCond_depends_on_fst`, `witness_orderTwo_entropy_sub`, `witness_twoModel_symm_sub`, `witness_twoModel_mismatch_zero_diff`, `witness_nonstationary_sharpness` |

## Intended-Domain Non-Vacuity & Sharpness

[`Witnesses.lean`](Papers/arxiv_2404_02167/Witnesses.lean) establishes joint satisfiability and sharpness on concrete
finite-alphabet processes:

- **Asymmetric 2-state chain (`Fin 2`, `n = 1`)**: `witness_asymTwo_entropy_sub` and
  `witness_asymTwo_entropy_ne` instantiate the main theorem on a stationary 2-state chain with
  stationary marginal `(3/7, 4/7)` and sequence `![0, 0, 1, 1]`, demonstrating a strictly non-zero
  boundary difference $\log(3/7) - \log(4/7) \ne 0$.
- **Non-reversible 3-state cyclic chain (`Fin 3`, `n = 1`)**: `revCondDist_cycleThree_ne` and
  `witness_cycleThree_nonreversible_eq` exhibit a genuinely non-reversible Markov chain
  (`revCondDist ≠ cycleThreeCond`) whose forward and backward sequence conditional entropies agree
  whenever initial and terminal contexts have equal stationary probability.
- **Higher-order context process (`Fin 2`, `n = 2`)**: `orderTwoCond_depends_on_fst` and
  `witness_orderTwo_entropy_sub` verify the theorem for a stationary order-2 context model on a
  length-5 sequence with boundary difference $\log(1/7) - \log(2/7)$.
- **Two-model symmetry and feature mismatch**: `witness_twoModel_symm_sub` instantiates the
  symmetric two-model theorem, while `witness_twoModel_mismatch_zero_diff` exhibits two models
  achieving $\Delta H = 0$ on `![0, 0, 1, 1, 0]` despite violating the tuple-level symmetry
  equation.
- **Non-stationary sharpness**: `witness_nonstationary_sharpness` shows that when stationarity
  fails on `Fin 2`, the unnormalized Bayes formula `revCondDist` is not a probability distribution
  and normalizing it violates the boundary log-marginal identity.
