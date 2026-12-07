# Completely Reachable Almost Group Automata (`arXiv:2409.19172v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of *Completely Reachable Almost Group Automata* by David Fernando Casas Torres (`arXiv:2409.19172v1`), including full self-contained proofs of all original results, the running 18-state example $\mathcal{E}_{18}$, and both cited external characterizations (Hoffman–Don Theorem 3.1 and Bondar–Volkov 2018).

## Source & Attribution

- **Title**: *Completely Reachable Almost Group Automata*
- **Author(s)**: David Fernando Casas Torres
- **Copyright**: Copyright © 2024 David Fernando Casas Torres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19172v1 (`arXiv:2409.19172v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Carriers

Deterministic finite automata $\mathcal{A} = \langle Q, \Sigma, \delta \rangle$ are modeled directly using `Cslib.FLTS Q α` (`Cslib.Foundations.Semantics.FLTS.Basic`), with extended word action `Cslib.FLTS.mtr`. Directed Rystsov graphs $\Gamma_k(\mathcal{A})$ and $\Gamma(\mathcal{A})$ use `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), and permutation-group actions, blocks of imprimitivity, primitivity, setwise stabilizers, and normal cores build directly on `Equiv.Perm`, `MulAction.IsBlock`, `MulAction.IsTrivialBlock`, `MulAction.IsPreprimitive`, `MulAction.IsPretransitive`, `MulAction.stabilizer`, and `Subgroup.normalCore` from Mathlib.

An almost-permutation automaton $\mathcal{A} = \langle Q, \Sigma_0 \cup \{a\} \rangle$ (`AlmostPermAutomaton Q α₀`) pairs permutation letters $\Sigma_0 \to \mathrm{Equiv.Perm}\ Q$ with a defect-1 letter $a : Q \to Q$, inducing an `FLTS Q (Option α₀)` and generated subgroup $G = \langle \Sigma_0 \rangle \le S_Q$. It is an *almost-group automaton* when $G$ is transitive and *standardized* when $e = \mathrm{excl}(a) \in \mathrm{coll}(a)$.

## Module Structure

- `Papers/arxiv_2409_19172/Defs.lean`: word and subset actions on `Cslib.FLTS`, reachability, synchronization, complete reachability, excluded/duplicated/collapsed sets, defect counting, imprimitivity systems, cores, `AlmostPermAutomaton`, and standardization invariance.
- `Papers/arxiv_2409_19172/NecessaryCondition.lean`: Proposition 1 and Corollary 1.
- `Papers/arxiv_2409_19172/RystsovGraph.lean`: inductive Rystsov graphs $\Gamma_k(\mathcal{A})$ and $\Gamma(\mathcal{A})$, termination and stabilization, and Theorem 2 (Bondar–Volkov 2018).
- `Papers/arxiv_2409_19172/Imprimitivity.lean`: Intermezzo (Proposition 3, Definition 1, Proposition 4), Hoffman–Don Theorem 3.1 (Theorem 1), Lemmas 1–4, primitive-group corollary, and Proposition 2.
- `Papers/arxiv_2409_19172/MainTheorem.lean`: Lemma 5, Corollary 2, stabilized duplication closure, Theorem 3, and the complete-reachability characterization corollaries (including the abelian/cyclic case).
- `Papers/arxiv_2409_19172/Examples.lean`: full verification of the running example $\mathcal{E}_{18}$ (`main.tex:240-254, 276-338, 396-407`) and the 6-state imprimitive non-vacuity witness `exampleImprimitive6`.
- `Papers/arxiv_2409_19172.lean`: top-level umbrella module exporting all submodules.

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2409_19172`.

| Paper item (`main.tex`) | Lean declaration |
| :--- | :--- |
| Theorem 1 (Hoffman–Don Thm. 3.1, Sec. 2, L149–152) | `hoffman_isPreprimitive_iff_completelyReachable`, `hoffman_isPreprimitive_iff_idempotent_completelyReachable` |
| Standardization invariance (Sec. 2, L173–180) | `AlmostPermAutomaton.exists_standardized_equiv` |
| Proposition 1 (Sec. 3, L196–200) | `AlmostPermAutomaton.isAlmostGroup_and_not_invariant_of_isCompletelyReachable` |
| Corollary 1 (Sec. 3, L220–222) | `AlmostPermAutomaton.not_isReachable_compl_of_isBlock_invariant` |
| Example $\mathcal{E}_{18}$ (Sec. 4.1, L240–254, 276–338, 396–407) | `exampleE18`, `exampleE18_gamma1_edges`, `exampleE18_rystsovComp_one`, `exampleE18_completelyReachable` |
| Lemma 1 (Sec. 4.1, L263–266) | `AlmostPermAutomaton.rystsovAdj_one_iff_exists_duplFromExclOne`, `AlmostPermAutomaton.rystsovAdj_one_iff_exists_inv_mem_duplFromExclOne` |
| Lemma 2 (Sec. 4.1, L342–345) | `AlmostPermAutomaton.isBlock_rystsovComp_one`, `AlmostPermAutomaton.two_le_ncard_rystsovComp_one` |
| Theorem 2 (Bondar–Volkov 2018, Sec. 4.1, L390–393) | `exists_product_defect_le_of_isStronglyConnectedLevel`, `isCompletelyReachable_of_rystsovGraph_stronglyConnected` |
| Primitive-group corollary (Sec. 4.1, L395) | `AlmostPermAutomaton.isCompletelyReachable_of_isPreprimitive` |
| Lemma 3 (Sec. 4.1, L415–419) | `AlmostPermAutomaton.rystsovNewEdge_succ_iff` |
| Lemma 4 (Sec. 4.1, L434–437) | `AlmostPermAutomaton.isBlock_rystsovComp`, `AlmostPermAutomaton.isNonTrivialBlock_rystsovComp_of_not_stronglyConnected` |
| Proposition 2 (Sec. 4.1, L446–448) | `AlmostPermAutomaton.isImprimitivitySystem_rystsovVerts` |
| Proposition 3 (Sec. 4.2, L467–472) | `stabilizer_conj_of_mem_imprimitivitySystem` |
| Definition 1 (Sec. 4.2, L481–486) | `blockSystemCore`, `blockCore`, `blockSystemCore_eq_blockCore`, `blockSystemCore_normal` |
| Proposition 4 (Sec. 4.2, L493–498) | `actsTransitivelyOn_all_of_mem` |
| Lemma 5 (Sec. 4.3, L519–523) | `AlmostPermAutomaton.exists_word_cover_dupl_of_adj_comp` |
| Corollary 2 (Sec. 4.3, L535–539) | `AlmostPermAutomaton.exists_word_cover_dupl_of_adj` |
| Theorem 3 (Sec. 4.3, L543–550) | `AlmostPermAutomaton.rystsovComp_invariant_of_not_stronglyConnected`, `AlmostPermAutomaton.isLetterInvariant_rystsovComp_of_stabilized` |
| Characterization & abelian corollaries (Sec. 4.3 / Sec. 5, L582, L587) | `AlmostPermAutomaton.isCompletelyReachable_iff_no_invariant_block_of_cores_transitive`, `AlmostPermAutomaton.isCompletelyReachable_iff_no_invariant_block_of_comm` |
