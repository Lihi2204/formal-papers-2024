# Lazy Abstraction for Markov Decision Processes (`arXiv:2406.00824`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dániel Szekeres, Kristóf Marussy, and István Majzik, *"A Lazy Abstraction Algorithm for Markov Decision Processes: Theory and Initial Evaluation"* (`arXiv:2406.00824`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Overview

This formalization covers all definitions, constraints, lemmas, theorems, and examples in the theoretical development of `main.tex` (Sections 2–3 and Appendix A):

- **MDPs & Symbolic MDPs** (`MDP.lean`, `SymbolicMDP.lean`): discrete-time Markov Decision Processes on arbitrary (possibly infinite) state and action spaces using Mathlib's `PMF`, finite-horizon and supremum reachability probabilities (`reachProb`, `maxReachProb`, `minReachProb`), the Bellman optimality equation for maximal reachability probability, symbolic MDPs with target-command extension `addTargetCmd` (`main.tex:231`), and bisimulation equivalence with the assignment-labeled MDP `assignMDP` (`M'`, `main.tex:468`).
- **Abstract Domains** (`AbstractDomain.lean`): Galois-connection abstract domains built directly on Mathlib's `GaloisConnection`, abstract post `evalAssignAbs`, three-valued abstract guard evaluation `evalBExprAbs`, refinement `IsBlock` (`block`), Boolean representability `IsBoolRepresentable`, and the concrete explicit-value (`explDomain`, `EXPL`) and semantic predicate (`predDomain`, `PRED`) domains from Table 1 (`main.tex:181-205`).
- **Probabilistic Adaptive Simulation Graphs (PASGs)** (`PASG.lean`): PASG structure (Definition 2), well-labeling constraints A1–D1 (Table 2), finished PASGs, induced PASG MDP `toMDP`, coverless history representation and reconstruction (`coverless`, `reconstruct`), **Lemma 1** (`abstract_enabledness`), and its covering-trace consequence (`covered_trace_simulation`).
- **Soundness of PASG Abstraction** (`Soundness.lean`): **Lemma 2** (`upper_soundness`), **Lemma 3** (`lower_soundness`), and **Theorem 1** (`bi_soundness`, proved for both maximal and minimal reachability probabilities via exact two-way strategy simulation without restricting to finite state spaces or memoryless strategies).
- **Soundness of Lazy Abstraction Combined with BRTDP** (`BRTDP.lean`): operational transition system `BRTDPStep` / `BRTDPReachable` interleaving PASG expansion, covering, abstract-label refinement, cover removal, Bellman backups on `U` and `L`, and cover-edge value propagation, proving **Lemma 4** (`upper_brtdp_soundness`), **Lemma 5** (`lower_brtdp_soundness`), and **Theorem 2** (`bi_brtdp_soundness`) via the strengthened abstract-label inductive invariant `∀ n ∈ N, ∀ s ∈ γ(L_a(n)), L(n) ≤ V(s) ≤ U(n)`.
- **Examples & Non-Degenerate Witnesses** (`Examples.lean`): the paper's running symbolic MDP (`runningMDP`, `main.tex:148-155`) plus an unconditional non-degenerate `EXPL` witness (`witnessMDP`, `witnessPASG`, and a 16-step `BRTDPReachable` trace) with distinct maximal (`1/2`) and minimal (`1/4`) reachability probabilities (`0 < 1/4 < 1/2 < 1`), colliding assignments in `M` vs `M'`, and covering edges merging distinct concrete states.

## Module Map

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2406_00824.lean` | Root re-export module |
| `Papers/arxiv_2406_00824/MDP.lean` | `History`, `MDP` (Def. 1), strategies, reachability probabilities, Bellman equation |
| `Papers/arxiv_2406_00824/SymbolicMDP.lean` | `SymbolicMDP`, `addTargetCmd`, `assignMDP` (`M'`), reachability preservation |
| `Papers/arxiv_2406_00824/AbstractDomain.lean` | `ThreeVal`, `AbstractDomain`, `IsBlock`, `explDomain` (`EXPL`), `predDomain` (`PRED`) |
| `Papers/arxiv_2406_00824/PASG.lean` | `PASG` (Def. 2), `WellLabeled` (Table 2), `Finished`, `coverless`/`reconstruct`, Lemma 1 |
| `Papers/arxiv_2406_00824/Soundness.lean` | Lemma 2 (`upper_soundness`), Lemma 3 (`lower_soundness`), Theorem 1 (`bi_soundness`) |
| `Papers/arxiv_2406_00824/BRTDP.lean` | `BRTDPState`, `BRTDPStep`, `BRTDPReachable`, Lemmas 4–5, Theorem 2 (`bi_brtdp_soundness`) |
| `Papers/arxiv_2406_00824/Examples.lean` | `runningMDP` (`main.tex:148-155`) and non-degenerate PASG/BRTDP soundness witnesses |

## Correspondence with `main.tex`

| Source Item (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2406_00824`) |
| :--- | :--- |
| Definition 1: MDP (`main.tex:133-135`) | `MDP`, `MDP.reachProb`, `MDP.maxReachProb`, `MDP.minReachProb` |
| Symbolic MDPs (`main.tex:141-147`) | `SymbolicMDP`, `SymbolicMDP.toMDP` |
| Running example (`main.tex:148-155`) | `runningMDP`, `runningMDP_init_enabled` |
| Abstract domains & Table 1 (`main.tex:165-205`) | `AbstractDomain`, `AbstractDomain.IsBlock`, `explDomain`, `predDomain`, `explDomain_isBlock_ofVal`, `predDomain_isBlock` |
| Target-command extension (`main.tex:231`) | `SymbolicMDP.addTargetCmd`, `SymbolicMDP.maxReachProb_addTargetCmd`, `SymbolicMDP.minReachProb_addTargetCmd` |
| Definition 2: PASG (`main.tex:237-239`) | `PASG`, `PASG.toMDP` |
| Table 2: Constraints A1–D1 (`main.tex:245-273`) | `PASG.WellLabeled`, `PASG.EdgeConsistent`, `PASG.Finished` |
| Coverless reconstruction (`main.tex:400`) | `PASG.coverless`, `PASG.reconstruct`, `PASG.coverless_reconstruct`, `PASG.reconstruct_coverless` |
| Lemma 1 (`lm:abstract_enabledness`, `main.tex:402-409`) | `PASG.abstract_enabledness` |
| Covering trace consequence (`main.tex:411`) | `PASG.covered_trace_simulation` |
| Lemma 2 (`thm:upper_soundness`, `main.tex:413-456`) | `PASG.upper_soundness`, `PASG.upper_soundness_of_hasTargetCmd` |
| Assignment-labeled MDP `M'` (`main.tex:468`) | `SymbolicMDP.assignMDP`, `SymbolicMDP.maxReachProb_assignMDP`, `SymbolicMDP.minReachProb_assignMDP` |
| Lemma 3 (`thm:lower_soundness`, `main.tex:458-472`) | `PASG.lower_soundness`, `PASG.lower_soundness_of_hasTargetCmd` |
| Theorem 1 (`thm:bi_soundness`, `main.tex:311-313, 474-477`) | `PASG.bi_soundness`, `PASG.bi_soundness_max`, `PASG.bi_soundness_min` |
| Lemma 4 (`thm:upper_brtdp_soundness`, `main.tex:479-494`) | `upper_brtdp_soundness` |
| Lemma 5 (`thm:lower_brtdp_soundness`, `main.tex:496-504`) | `lower_brtdp_soundness` |
| Theorem 2 (`thm:bi_brtdp_soundness`, `main.tex:327-329, 506-509`) | `bi_brtdp_soundness` |
| Non-degenerate PASG & BRTDP witnesses | `witnessPASG_wellLabeled_and_finished`, `witnessBRTDP_soundness_witness`, `witnessPASG_reachProb_values` |

## Source & Attribution

- **Title**: *A Lazy Abstraction Algorithm for Markov Decision Processes: Theory and Initial Evaluation*
- **Author(s)**: Dániel Szekeres, Kristóf Marussy, István Majzik
- **Copyright**: Copyright © 2024 Dániel Szekeres, Kristóf Marussy, István Majzik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00824 (`arXiv:2406.00824v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
