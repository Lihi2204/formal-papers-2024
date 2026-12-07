# Tolerant Quantum Junta Testing (`arXiv:2411.02244`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Tolerant Quantum Junta Testing* by Zhaoyang Chen,
Lvzhou Li, and Jingquan Luo (`arXiv:2411.02244v1`), in `FormalPapers` under namespace
`Papers.arxiv_2411_02244`.

## Source & Attribution

- **Title**: *Tolerant Quantum Junta Testing*
- **Author(s)**: Zhaoyang Chen, Lvzhou Li, Jingquan Luo
- **Copyright**: Copyright © 2024 Zhaoyang Chen, Lvzhou Li, Jingquan Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.02244 (`arXiv:2411.02244v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper constructs the first tolerant quantum `k`-junta testing algorithm, which is
non-adaptive and requires no access to `U†`. For any `k ≥ 1`, `ε ∈ (0, 1)`, and `ρ ∈ (0, 1)`,
given oracle access to an `n`-qubit unitary `U`:

- If `U` is `(√ρ / 8) ε`-close to some quantum `k`-junta in normalized phase-invariant
  Frobenius distance, the tester accepts with probability at least `2 / 3`.
- If `U` is `ε`-far from every quantum `k`-junta, the tester rejects with probability at
  least `2 / 3`.
- The query complexity is `O(k (log k + 1) / (ε² ρ (1 - ρ)^k))` for all `k ≥ 1`, and
  `O(k log k / (ε² ρ (1 - ρ)^k))` for all `k ≥ 2`.

All 26 compiled items in `main.tex` (`arXiv:2411.02244v1`: 8 definitions, 2 facts,
10 lemmas, 1 proposition, 1 theorem, 3 algorithms, and 1 problem) are formalized and proved
unconditionally.

## Axioms

Every cited auxiliary result used in the paper — Dinur–Safra / Friedgut's `p`-biased measure
bound for `t`-intersecting families (`lemma_biased_measure_bound`), Wang's distance–influence
lower bound via polar decomposition (`lemma_far_from_k_juntas`), Baranyai's legal cover
packing (`lemma_legal_collection`, via `PaperLib.Combinatorics.Hypergraph.BaranyaiRegular`),
and Chen–Nadimpalli–Yuen's Bell-basis influence estimator (`lemma_influence_estimator`) — is
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Upstream Reuse

The formalization builds directly on canonical upstream libraries:

- **`PaperLib`**: `PaperLib.Combinatorics.Hypergraph.BaranyaiRegular`
  (`Hypergraph.baranyai_partition`) for Baranyai's theorem in `lemma_legal_collection`.
- **`Cslib` & `CslibFrontier`**:
  - `CslibFrontier.Foundations.Quantum.{Pauli,Bell,Measurement}` (`pauliX`, `pauliZ`,
    `maxEntangled`, `measure`) for the quantum oracle model, CJ state, and Bell measurement;
  - `CslibFrontier.Foundations.LinearAlgebra.Matrix.{PolarDecomposition,UnitaryGroup}`
    (`Matrix.exists_unitary_polar`, `Matrix.trace_conjTranspose_mul_eq_traceNorm_of_polar`,
    `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`) for `lemma_far_from_k_juntas`;
  - `CslibFrontier.Probability.{Chernoff,Product}` and
    `CslibFrontier.Probability.PMF.{Event,EventBind,Uniform}` for the multiplicative Chernoff
    bounds, product PMFs, and two-stage probability composition.
- **`Mathlib`**: finite Hilbert spaces (`EuclideanSpace`), matrix spectrum (`CFC.sqrt`,
  `IsHermitian.spectral_theorem`), `PMF`, and combinatorics.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2411_02244.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2411_02244/Defs.lean` | Core definitions and the `NonAdaptiveUnitaryTester` model |
| `Papers/arxiv_2411_02244/IntersectingFamilies.lean` | Dinur–Safra/Friedgut `p`-biased measure bound, Chernoff & union bounds |
| `Papers/arxiv_2411_02244/PauliInfluence.lean` | Pauli basis Parseval identity, operator metric, influence–distance lemmas |
| `Papers/arxiv_2411_02244/Reduction.lean` | Section 3 reduction from quantum `k`-juntas to quantum `k`-part juntas |
| `Papers/arxiv_2411_02244/RhoInfluence.lean` | Baranyai legal cover packing and `ρ`-subset influence comparison |
| `Papers/arxiv_2411_02244/Estimator.lean` | Algorithm 2 (`lemma_influence_estimator`), Algorithm 1 (`lemma_rho_bound`), and counterexample witness |
| `Papers/arxiv_2411_02244/MainResult.lean` | Algorithm 3, Theorem 1.3 (`theorem_main_result`), and `2`-qubit witnesses |

## Fidelity Table

| Source Item | Location | Lean Declaration | Module | Status | Axioms | Notes |
|---|---|---|---|---|---|---|
| Def. 1.1 (Tolerant testing) | `main.tex:93-99` | `IsTolerantTester` | `Defs.lean` | Proved / Defined | Standard Lean axioms | Exact (`IsEpsClose`, `IsEpsFar`) |
| Problem 1.2 | `main.tex:122-124` | `IsTolerantQuantumJuntaTester` | `Defs.lean` | Defined | Standard Lean axioms | Non-adaptive, no `U†` |
| Theorem 1.3 | `main.tex:126-133` | `theorem_main_result`, `theorem_main_result_k_ge_two` | `MainResult.lean` | Proved | Standard Lean axioms | Both `k ≥ 1` (`log k + 1`) and `k ≥ 2` (`log k`) |
| Lemma 2.1 | `main.tex:236-238` | `lemma_biased_measure_bound` | `IntersectingFamilies.lean` | Proved | Standard Lean axioms | Unconditional via left-shifting |
| Fact 2.2 | `main.tex:242-247` | `fact_chernoff_upper`, `fact_chernoff_lower`, `fact_chernoff_two_sided` | `IntersectingFamilies.lean` | Proved | Standard Lean axioms | Via `CslibFrontier.Probability.Chernoff` |
| Fact 2.3 | `main.tex:249-252` | `fact_union_bound`, `fact_union_bound_fin` | `IntersectingFamilies.lean` | Proved | Standard Lean axioms | Finite union bound |
| Def. 2.4 | `main.tex:258-262` | `IsQuantumJuntaOn`, `IsQuantumKJunta` | `Defs.lean`, `PauliInfluence.lean` | Defined / Proved | Standard Lean axioms | `isQuantumKJunta_iff_exists_card_eq` for `k ≤ n` |
| Def. 2.5 | `main.tex:266-270` | `hsInner`, `frobeniusNorm`, `operatorDist` | `Defs.lean`, `PauliInfluence.lean` | Defined / Proved | Standard Lean axioms | Exact phase-invariant Frobenius metric |
| Def. 2.6 | `main.tex:299-303` | `pauliString`, `pauliCoeff`, `pauliSupport`, `influence` | `Defs.lean` | Defined | Standard Lean axioms | Pauli basis & influence |
| Lemma 2.7 | `main.tex:307-313` | `lemma_properties_of_influence` | `PauliInfluence.lean` | Proved | Standard Lean axioms | Monotonicity & subadditivity |
| Lemma 2.8 | `main.tex:317-341` | `lemma_close_to_k_juntas` | `PauliInfluence.lean` | Proved | Standard Lean axioms | `Inf_U[Tᶜ] ≤ 2 ε²` |
| Lemma 2.9 | `main.tex:376-379` | `lemma_far_from_k_juntas` | `PauliInfluence.lean` | Proved | Standard Lean axioms | Unconditional via polar decomposition |
| Def. 3.1 | `main.tex:392-399` | `partUnion`, `IsQuantumKPartJunta`, `IsCloseToKPartJunta`, `IsFarFromKPartJunta` | `Defs.lean` | Defined | Standard Lean axioms | Partition quantum `k`-part juntas |
| Lemma 3.2 | `main.tex:403-410` | `lemma_approximate_be_k_part` | `Reduction.lean` | Proved | Standard Lean axioms | Close to `k`-junta → `2 ε²`-close to `k`-part junta |
| Lemma 3.3 | `main.tex:414-436` | `lemma_violate_be_k_part` | `Reduction.lean` | Proved | Standard Lean axioms | Far from `k`-junta → `(ε²/8)`-far w.p. `≥ 5/6` |
| Proposition 3.4 | `main.tex:442-464` | `proposition_reduction_to_part_juntas`, `proposition_reduction_to_part_juntas_tester` | `Reduction.lean` | Proved | Standard Lean axioms | Preserves exact query complexity |
| Def. 4.1 & 4.2 | `main.tex:472-478` | `rhoSubsetPMF`, `rhoSubsetInfluence` | `Defs.lean`, `RhoInfluence.lean` | Defined / Proved | Standard Lean axioms | `ρ`-biased subset & `ρ`-subset influence |
| Lemma 4.3 | `main.tex:480-483` | `lemma_rho_influence_and_influence` | `RhoInfluence.lean` | Proved | Standard Lean axioms | `(ρ/3) Inf ≤ E[Inf] ≤ Inf` |
| Algorithm 1 | `main.tex:492-516` | `rhoEstimatorQueries`, `rhoEstimatorPMF`, `rhoInfluenceEstimate` | `Estimator.lean` | Defined | Standard Lean axioms | `ρ`-subset influence estimator |
| Lemma 4.4 | `main.tex:519-553` | `lemma_rho_bound` | `Estimator.lean` | Proved (repaired) | Standard Lean axioms | `0 ≤ v_S^ρ` in item 2; see Formalization Notes |
| Lemma 4.5 | `main.tex:556-559` | `lemma_influence_estimator` | `Estimator.lean` | Proved | Standard Lean axioms | Exact `Pr[X = 1] = Inf_U[S]` |
| Algorithm 2 | `main.tex:562-579` | `partialBellUnitary`, `influenceEstimatorPMF`, `influenceEstimatorTester` | `Estimator.lean` | Defined / Proved | Standard Lean axioms | Single-query CJ-state Bell measurement |
| Algorithm 3 | `main.tex:597-616` | `tolerantPartJuntaTester`, `tolerantQuantumJuntaTester` | `MainResult.lean` | Defined / Proved | Standard Lean axioms | Uses `β = ε² / 8` per proof; see Formalization Notes |
| Def. A.1 | `main.tex:654-656` | `IsCover`, `IsLegalCollectionOfCovers` | `Defs.lean` | Defined | Standard Lean axioms | Legal collections of `s'`-covers |
| Lemma A.2 | `main.tex:660-664` | `lemma_legal_collection` | `RhoInfluence.lean` | Proved | Standard Lean axioms | Existence via Baranyai + tightness |

## Non-Vacuity Witnesses

In `Papers/arxiv_2411_02244/MainResult.lean`, two concrete `2`-qubit unitaries inhabit both
regimes of Theorem 1.3 for `k = 1`, `ε = 1 / 2`, and every `ρ ∈ (0, 1)`:

- `pauliX0Unitary` (`X ⊗ I`): proved to be a quantum `1`-junta (`pauliX0Unitary_isQuantumKJunta`)
  and `((√ρ / 8) ε)`-close to a quantum `1`-junta (`pauliX0Unitary_isCloseToQuantumKJunta`).
- `swapUnitary` (`SWAP`): proved to have exact Pauli expansion `(I⊗I + X⊗X + Y⊗Y + Z⊗Z) / 2`
  (`pauliCoeff_swap`), influence `3 / 4` on every nonempty subset (`influence_swap_of_nonempty`),
  and to be `(1 / 2)`-far from every quantum `1`-junta (`swapUnitary_isFarFromQuantumKJunta`).

## Formalization Notes

1. **Strict vs. non-strict lower bound in Lemma 4.4, item 2
   (`main.tex:524`, `arXiv:2411.02244v1`)**: Item 2 of Lemma 4.4 writes
   `0 < v_S^ρ ≤ (1 + γ) ρ β / 4` whenever `E_{S' ~_ρ S}[Inf_U[φ_ℐ(S')]] ≤ ρ β / 4`.
   When `U = I` (the identity unitary, a quantum `0`-junta), every subset has influence `0`,
   so every run of Algorithm 1 produces `X^i = 0` deterministically and hence `v_S^ρ = 0`,
   violating strict `0 < v_S^ρ`. This counterexample is formalized under standard Lean axioms in
   `Papers.arxiv_2411_02244.rhoInfluenceEstimate_eq_zero_of_one` (`Estimator.lean`). The proof
   in `main.tex:550-553` and Theorem 1.3 only require `0 ≤ v_S^ρ ≤ (1 + γ) ρ β / 4`,
   which is the sharp statement proved in `Papers.arxiv_2411_02244.lemma_rho_bound`.

2. **Parameter `β` in Algorithm 3 (`main.tex:606`) vs. proof (`main.tex:586-593`,
   `arXiv:2411.02244v1`)**: The proof in Section 4.3 (`main.tex:590`) sets `β = ε² / 8`, so that
   `(√ρ / 8) ε`-closeness to a quantum `k`-junta yields `(ρ ε² / 32) = (ρ β / 4)`-closeness to a
   `k`-part junta, while `ε`-farness yields `(ε² / 8) = β`-farness, separating the two cases at
   threshold `9 ρ β / 32` (`(1 - 1/8)(ρ β / 3) = 7 ρ β / 24 > 9 ρ β / 32 = (1 + 1/8)(ρ β / 4)`).
   Line 606 of Algorithm 3 contains a typographical `β = ε² / 16` for which the close-case
   `k`-part junta premise `ρ β / 4 = ρ ε² / 64` fails on `((√ρ / 8) ε)`-close unitaries, as
   witnessed under standard Lean axioms by
   `Papers.arxiv_2411_02244.algorithm3_beta_div16_counterexample` (`MainResult.lean`).
   Following the proof, `tolerantQuantumJuntaTester` uses `β = ε² / 8`.

3. **Query complexity notation at `k = 1` (`main.tex:132`, `arXiv:2411.02244v1`)**: Because
   `log 1 = 0`, the literal factor `k log k` vanishes at `k = 1`, whereas any valid tolerant
   quantum `1`-junta tester on `2` qubits requires at least `1` query (witnessed under standard
   Lean axioms by `Papers.arxiv_2411_02244.query_bound_k_eq_one_impossible`, `MainResult.lean`),
   and Algorithm 3 uses `l = 24 k² ≥ 24` parts and `m = ⌈C k log l / (γ² β ρ (1 - ρ)^k)⌉` queries.
   We prove both the universal bound `O(k (log k + 1) / (ε² ρ (1 - ρ)^k))` for all `k ≥ 1`
   (`theorem_main_result`) and the literal `O(k log k / (ε² ρ (1 - ρ)^k))` bound for all `k ≥ 2`
   (`theorem_main_result_k_ge_two`).
