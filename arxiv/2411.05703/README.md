# Formalization of *On properties of Schmidt Decomposition* (`arXiv:2411.05703v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Mithilesh Kumar's paper *"On properties of Schmidt
Decomposition"* (`arXiv:2411.05703v2`), covering all definitions, observations, lemmas,
theorems, and corollaries across Sections I–III of `main.tex`
and the local-unitary Schmidt-basis diagram `Schmidt.png`.

Three literal statements in `arXiv:2411.05703v2` (Theorems 1, 2, and 8) omit boundary/normality
hypotheses needed as stated; each discrepancy is verified by an explicit counterexample theorem
under standard Lean axioms and proved in its sharp repaired form (logged in
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *On properties of Schmidt Decomposition*
- **Author(s)**: Mithilesh Kumar
- **Copyright**: Copyright © 2024 Mithilesh Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05703 (`arXiv:2411.05703v2`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2411.05703v2` (`main.tex`,
  493 lines, plus Figure 1 `Schmidt.png`).
- **Namespace**: All declarations live in `Papers.arxiv_2411_05703` and are re-exported by
  [`Papers/arxiv-2411.05703.lean`](Papers/arxiv_2411_05703/).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2411_05703/Defs.lean) | Pure quantum states (`stdKet`, `pureDensityMatrix`, reusing `QuantumInformation.IsNormalizedState`), bipartite matrices & unitaries (`coeffMatrix`, `ketProd`, `bipartiteUnitaryAct`), multipartite product kets & partial traces (`piKet`, `localUnitaryAct`, `subsetSplit`, `reducedDensityMatrix`, `matricize`), and purifications (`IsPurification`). |
| [`Basic.lean`](Papers/arxiv_2411_05703/Basic.lean) | Positive and nonnegative multipartite Schmidt decompositions (`IsSchmidtDecomposition`, `IsNonnegSchmidtDecomposition`), Schmidt rank (`HasSchmidtRank`, `IsSchmidtDecomposable`, `schmidtNumber`), Schmidt coefficient multisets (`HasSchmidtCoeffs`), Schmidt bases & equivalence (`IsSchmidtBasis`, `SchmidtBasisEquiv`), Schmidt dimension (`HasSchmidtDimension`, Definition 1), and canonical subsystem equivalences (`TwoPart`, `ThreePart`, `AppendPart`). |
| [`SpectrumAndTripartite.lean`](Papers/arxiv_2411_05703/SpectrumAndTripartite.lean) | Bipartite SVD universality (`exists_bipartite_schmidt_ketProd`, `bipartite_isSchmidtDecomposable`), Theorem 1 (`nonzeroEigenvalues_reducedDensityMatrix_eq`, `eigenvalues_reducedDensityMatrix_eq_of_card_eq`, GHZ counterexample `errata_thm1_ghz_zero_eigenvalue_counterexample`), repaired Theorem 2 (`tripartite_isSchmidtDecomposable_iff`), and the 3-qubit `|W⟩` state (`wState`, `not_isSchmidtDecomposable_wState`, `eigenvalues_singleSite_reducedDensityMatrix_wState_eq`, and Theorem 2 counterexamples). |
| [`UnitaryAndPurification.lean`](Papers/arxiv_2411_05703/UnitaryAndPurification.lean) | Theorem 3 (`exists_localUnitaryAct_eq_iff_same_schmidtCoeffs`), Observations 1–3 (`two_qubit_schmidtBasis_rank_one`, `two_qubit_schmidtBasis_rank_two`, `no_schmidtRank_three_three_qubits`, `schmidtRank_le_two_pow_div_two_qubits`, `exists_balanced_bipartition_state_achieving_two_pow_div_two`), Lemma 1 (`exists_unitary_of_isPurification`, `exists_isometry_of_isPurification`), and Theorem 10 (`purification_schmidtDecomposable_dichotomy`, `isSchmidtDecomposable_purification_iff_across_spaces`). |
| [`ReducedRankAndTensor.lean`](Papers/arxiv_2411_05703/ReducedRankAndTensor.lean) | Theorem 5 (`bipartite_reducedDensityMatrices_eq`), Theorem 6 (`tripartite_reducedDensityMatrices_eq`), Theorem 7 (`schmidtNumber_eq_rank_reducedDensityMatrix`), repaired Theorem 8 (`abs_sub_schmidtNumber_le`, `abs_ite_schmidtNumber_sub_le`, counterexample `errata_thm8_zero_coeff_counterexample`), Observation 4 (`linear_combination_not_necessarily_schmidtDecomposable`), and Theorem 9 (`hasSchmidtDimension_regroupedTensorState`, `card_regroupings_eq_choose`). |
| [`ComplexityDefs.lean`](Papers/arxiv_2411_05703/ComplexityDefs.lean) | Binary-encoded `SCHMIDT-PARTITION` instance carrier (`SchmidtPartitionInstance`, `encodeSchmidtPartition`), quantum bipartition semantics (`HasBipartiteSchmidtState`, `schmidtPartitionLanguage`), equivalence with combinatorial subset products and `Real.log` sums (`hasBipartiteSchmidtState_iff_prod`, `hasBipartiteSchmidtState_iff_log`), unconditional membership in `Computability.InNP` (`schmidtPartitionLanguage_inNP`), and separation witnesses (`schmidtPartition_witness_separation`). |
| [`Complexity.lean`](Papers/arxiv_2411_05703/Complexity.lean) | Elementary quadratic bound on `Nat.nth Nat.Prime` (`nth_prime_le`), polynomial-time Karp reduction from `Computability.exactThreeCoverLanguage` (`x3cToSchmidtPartition`, `polyTimeManyOneReducible_exactThreeCover_schmidtPartition`), Theorem 4 (`schmidtPartitionLanguage_isNPComplete`), and Corollary 1 (`maxBipartiteSchmidtNumber`, `highestSchmidtThresholdLanguage_isNPComplete`, `inP_schmidtPartition_of_computableInPolyTime_maxBipartiteSchmidtNumber`). |

## Source-to-Lean Correspondence & Formalization Notes

| Source item (`main.tex`) | Lean declarations | Notes |
| :--- | :--- | :--- |
| Bipartite/multipartite Schmidt forms (Eqs. 1–4, lines 121–137; 143) | `IsSchmidtDecomposition`, `exists_bipartite_schmidt_ketProd`, `bipartite_isSchmidtDecomposable` | Proved via canonical unitary reduced SVD. |
| Theorem 1 (lines 144–161) | `nonzeroEigenvalues_reducedDensityMatrix_eq`, `eigenvalues_reducedDensityMatrix_eq_of_card_eq` | Repaired statement for nonzero eigenvalues / equal-dimension subsystems; see [Formalization Notes](#formalization-notes). |
| Theorem 2 (`thm:tripartite`, lines 167–226) & `\|W⟩` (lines 163–242) | `tripartite_isSchmidtDecomposable_iff`, `wState`, `not_isSchmidtDecomposable_wState`, `eigenvalues_singleSite_reducedDensityMatrix_wState_eq` | Repaired simultaneous rectangular SVD + orthogonal-row `S` criterion; see [Formalization Notes](#formalization-notes). |
| Theorem 3 (`thm:multiUnitary`, lines 244–268) & Fig. 1 (`Schmidt.png`) | `exists_localUnitaryAct_eq_iff_same_schmidtCoeffs`, `schmidtBasisEquiv_of_isSchmidtBasis` | Includes intrinsic uniqueness of Schmidt coefficient multisets (`hasSchmidtCoeffs_unique`). |
| Observations 1–3 (lines 277–286) | `two_qubit_schmidtBasis_rank_one`, `two_qubit_schmidtBasis_rank_two`, `not_two_qubit_schmidtBasis_of_gt_two`, `three_qubit_tri_schmidtBasis_equiv`, `three_qubit_bi_schmidtBasis_equiv`, `no_schmidtRank_three_three_qubits`, `schmidtRank_le_two_pow_div_two_qubits`, `exists_balanced_bipartition_state_achieving_two_pow_div_two` | Two-qubit and three-qubit Schmidt bases plus the general `2^(n/2)` bipartition bound and equality witness. |
| `SCHMIDT-PARTITION` (lines 287–290), Theorem 4 (`thm:Spart`, lines 291–296) | `SchmidtPartitionInstance`, `hasBipartiteSchmidtState_iff_log`, `schmidtPartitionLanguage_inNP`, `schmidtPartitionLanguage_isNPComplete` | Line 288 omits `K` from the `Input:` line and introduces `K` in `Task:` (line 289); formalized via `(dims, threshold)`. The paper's proof (lines 294–296) reduces `SCHMIDT-PARTITION` forward to logarithmic Subset Sum (establishing containment rather than hardness, and exponential blowup in binary under $a_i \mapsto 2^{a_i}$). The formalization proves the paper's `Real.log` equivalence and `InNP` containment directly, and proves NP-completeness of binary `SCHMIDT-PARTITION` via a polynomial-time Karp reduction from `Computability.exactThreeCoverLanguage`. |
| Corollary 1 (lines 298–300) | `maxBipartiteSchmidtNumber`, `schmidtRank_le_maxBipartiteSchmidtNumber`, `exists_state_achieving_maxBipartiteSchmidtNumber`, `highestSchmidtThresholdLanguage_isNPComplete`, `inP_schmidtPartition_of_computableInPolyTime_maxBipartiteSchmidtNumber` | Captures both the NP-complete threshold decision version and the search-to-decision polynomial-time reduction for computing `maxBipartiteSchmidtNumber`. |
| Theorems 5–7 (`thm:reduced`, `thm:reducedTripartite`, lines 301–384) | `bipartite_reducedDensityMatrices_eq`, `tripartite_reducedDensityMatrices_eq`, `schmidtNumber_eq_rank_reducedDensityMatrix` | Generalized to arbitrary finite multipartite systems (`reducedDensityMatrix_pureDensityMatrix_eq_matricize_mul_conjTranspose`). |
| Theorem 8 (lines 386–411) | `abs_sub_schmidtNumber_le`, `abs_ite_schmidtNumber_sub_le` | Adds the tacit `α ≠ 0`, `β ≠ 0` assumption used in line 408; see [Formalization Notes](#formalization-notes). |
| Observation 4 (lines 413–415) | `linear_combination_not_necessarily_schmidtDecomposable`, `two_term_linear_combination_not_schmidtDecomposable` | Demonstrated via the 3-qubit `\|W⟩` state. |
| Definition 1 & Theorem 9 (lines 417–442) | `HasSchmidtDimension`, `hasSchmidtDimension_regroupedTensorState`, `card_regroupings_eq_choose`, `regrouped_tensor_hasSchmidtDimension_and_card` | Uses `Composition` to enumerate valid regroupings as `(m - 1).choose (n - 1)`. |
| Lemma 1 (`thm:twopure`, lines 455–473) & Theorem 10 (lines 474–479) | `exists_unitary_of_isPurification`, `exists_isometry_of_isPurification`, `purification_schmidtDecomposable_dichotomy`, `isSchmidtDecomposable_purification_iff_across_spaces`, `exists_two_qubit_purification_dichotomy_witnesses` | Theorem 10's wording (*"either Schmidt decomposable or not"*) is proved in its intended sense via Lemma 1 + Theorem 3: for a fixed multipartite density matrix $\rho$, either every equal-dimension purification is Schmidt decomposable or none is. |

## Formalization Notes

This document records the statement discrepancies identified while formalizing Mithilesh Kumar,
*"On properties of Schmidt Decomposition"* (`arXiv:2411.05703v2`), in
`main.tex`. Every counterexample theorem below is proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on normalized quantum states,
and each theorem has a sharp repaired formalization in `Papers.arxiv_2411_05703`.

### 1. Theorem 1 — Zero Eigenvalue Multiplicities Across Unequal Subsystems (`main.tex`, lines 144–161)

- **Source claim (`main.tex`, lines 144–146)**: *"If $\lvert\psi\rangle$ is multipartite Schmidt
  decomposable state, then the eigenvalues of reduced density matrices of any subsystem are the
  same."*
- **Discrepancy**: Comparing the full spectra of reduced density matrices $\rho^{S_1}$ and
  $\rho^{S_2}$ across subsystems of different Hilbert-space dimensions ($\dim{\mathcal{H}_{S_1}} \neq
  \dim{\mathcal{H}_{S_2}}$) fails because zero eigenvalues occur with different multiplicities
  $\dim{\mathcal{H}_{S_k}} - r$, where $r$ is the Schmidt rank. Specifically, for the normalized
  Schmidt-decomposable 3-qubit GHZ state $\lvert\mathrm{GHZ}\rangle = \frac{1}{\sqrt{2}}(\lvert
  000\rangle + \lvert 111\rangle)$, the two-qubit reduced density matrix $\rho^{\{0,1\}}$ is
  $4 \times 4$ of rank $2$ (hence has eigenvalue $0$ with multiplicity $2$), whereas the
  single-qubit reduced density matrix $\rho^{\{2\}} = \frac{1}{2} I_2$ has no zero eigenvalues.
- **Counterexample (`Papers.arxiv_2411_05703.errata_thm1_ghz_zero_eigenvalue_counterexample`)**:
  Formalized in [`SpectrumAndTripartite.lean`](Papers/arxiv_2411_05703/SpectrumAndTripartite.lean) on `ghzState`, proving
  `0` lies in the eigenvalue multiset of `reducedDensityMatrix {0, 1} (pureDensityMatrix ghzState)`
  and not in that of `reducedDensityMatrix {2} (pureDensityMatrix ghzState)`.
- **Sharp repair**:
  - `Papers.arxiv_2411_05703.nonzeroEigenvalues_reducedDensityMatrix_eq`: the multisets of
    *nonzero* eigenvalues of $\rho^{S_1}$ and $\rho^{S_2}$ coincide for arbitrary nonempty proper
    subsystems.
  - `Papers.arxiv_2411_05703.eigenvalues_reducedDensityMatrix_eq_of_card_eq`: the full eigenvalue
    multisets coincide whenever $\dim{\mathcal{H}_{S_1}} = \dim{\mathcal{H}_{S_2}}$.

### 2. Theorem 2 (`thm:tripartite`) — Positive Commutativity vs. Simultaneous Diagonalization and Scaled Unitarity (`main.tex`, lines 167–226)

- **Source claim (`main.tex`, lines 167–173)**: *"A tripartite state $\lvert\psi\rangle$ is Schmidt
  decomposable if and only if (1) the matrix set $\mathcal{A}$ commutes positively, and (2) the
  matrix $S = [\mathrm{diag}(P^\dagger A_i Q^\dagger)]$ is scaled unitary."*
- **Discrepancies**:
  1. **Condition (1) does not guarantee simultaneous unitary diagonalization $(P, Q)$**: Positive
     commutativity (mutual commutativity of $\{A_i A_i^\dagger\}_i$ and of $\{A_i^\dagger A_i\}_i$)
     does not imply that all slices $A_i$ share a common pair of left and right singular-vector
     unitaries $(P, Q)$ (which additionally requires $A_i A_j^\dagger$ and $A_i^\dagger A_j$ to be
     normal). Even on the paper's own $\lvert W\rangle$ example (`main.tex`, lines 174–214), the
     stated matrices $P^\dagger A_1 Q^\dagger$ and $S$ reflect a miscalculation: because $A_0 A_1^\dagger$
     for $\lvert W\rangle$ is not normal, *no* pair $(P, Q) \in U(2) \times U(2)$ simultaneously
     diagonalizes $A_0$ and $A_1$.
  2. **Scaled unitarity of $S$ is too strong when Schmidt coefficients are unequal**: Even for a
     Schmidt-decomposable state $\lvert\psi\rangle = \sum_{\ell=1}^r \lambda_\ell \lvert e_{A,\ell}
     \rangle \lvert e_{B,\ell} \rangle \lvert e_{C,\ell} \rangle$, the $\ell$-th row of $S$ has
     squared norm $\lambda_\ell^2$. Thus $S S^\dagger = \mathrm{diag}(\lambda_\ell^2)$ has orthogonal
     rows, and is a scalar multiple of the identity ($c I$) only when all $\lambda_\ell$ are equal
     (and $r = \min(d_B, d_C)$). For instance, $\lvert\psi\rangle = \sqrt{2/3}\lvert 000\rangle +
     \sqrt{1/3}\lvert 111\rangle$ is normalized and Schmidt decomposable, yet $S S^\dagger$ cannot
     be a scalar multiple of $I_2$ for any simultaneous diagonalizing pair $(P, Q)$.
- **Counterexamples**:
  - `Papers.arxiv_2411_05703.errata_thm2_wState_commutesPositively_no_simulDiag`: proves
    `wState` satisfies `CommutesPositively` yet admits no unitary pair `(P, Q)` simultaneously
    diagonalizing its slices `tripartiteSlice ψW i`.
  - `Papers.arxiv_2411_05703.errata_thm2_unequal_schmidt_not_scalar_unitary`: proves
    $\sqrt{2/3}\lvert 000\rangle + \sqrt{1/3}\lvert 111\rangle$ is normalized and Schmidt
    decomposable, yet for every simultaneously diagonalizing unitary pair `(P, Q)`, no `c : ℂ`
    satisfies `diagColMatrix ψ P Q * (diagColMatrix ψ P Q)ᴴ = c • 1`.
- **Sharp repair (`Papers.arxiv_2411_05703.tripartite_isSchmidtDecomposable_iff`)**: A tripartite
  state is Schmidt decomposable if and only if there exist unitaries $P \in U(d_B)$ and
  $Q \in U(d_C)$ that simultaneously rectangular-diagonalize all slices $P^\dagger A_i Q^\dagger$
  and render $S S^\dagger$ diagonal (i.e., $(S S^\dagger)_{\ell m} = 0$ for $\ell \neq m$),
  matching line 224 (`SS^\dagger ≠ diagonal`) and still refuting $\lvert W\rangle$
  (`not_isSchmidtDecomposable_wState`).

### 3. Theorem 8 — Omitted Nonzero-Scalar Hypotheses (`main.tex`, lines 386–411)

- **Source claim (`main.tex`, lines 386–390)**: *"Given three multipartite Schmidt decomposable
  states $\lvert\psi\rangle, \lvert\phi\rangle$ and $\lvert\gamma\rangle$ such that
  $\lvert\psi\rangle = \alpha\lvert\phi\rangle + \beta\lvert\gamma\rangle$, then
  $\mathrm{Sch}(\psi) \ge \lvert \mathrm{Sch}(\phi) - \mathrm{Sch}(\gamma)\rvert$."*
- **Discrepancy**: The proof at `main.tex`, line 408 applies $\mathrm{rank}(\alpha A_\phi) =
  \mathrm{rank}(A_\phi)$ and $\mathrm{rank}(\beta A_\gamma) = \mathrm{rank}(A_\gamma)$, which
  requires $\alpha \neq 0$ and $\beta \neq 0$. Taking $\alpha = 0$, $\beta = 1$,
  $\lvert\phi\rangle = \frac{1}{\sqrt{3}}(\lvert 000\rangle + \lvert 111\rangle + \lvert 222\rangle)$
  ($\mathrm{Sch}(\phi) = 3$), and $\lvert\gamma\rangle = \lvert\psi\rangle = \lvert 000\rangle$
  ($\mathrm{Sch}(\gamma) = \mathrm{Sch}(\psi) = 1$) gives normalized Schmidt-decomposable states
  violating the unguarded bound ($1 < \lvert 3 - 1\rvert = 2$).
- **Counterexample (`Papers.arxiv_2411_05703.errata_thm8_zero_coeff_counterexample`)**:
  Formalized in [`ReducedRankAndTensor.lean`](Papers/arxiv_2411_05703/ReducedRankAndTensor.lean) on 3-qutrit states.
- **Sharp repair**:
  - `Papers.arxiv_2411_05703.abs_sub_schmidtNumber_le`: adds `ha : a ≠ 0` and `hb : b ≠ 0`.
  - `Papers.arxiv_2411_05703.abs_ite_schmidtNumber_sub_le`: unconditional version with
    indicator weights `(if a = 0 then 0 else (schmidtNumber φ : ℤ))` and
    `(if b = 0 then 0 else (schmidtNumber γ : ℤ))`.
