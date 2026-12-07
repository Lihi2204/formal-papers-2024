# Special Stable Matrices and Their Non-square Counterpart

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `VO2.tex` of Steven W. Su's preprint *Special Stable Matrices and Their Non-square Counterpart* (`arXiv:2401.00367`). Compiling Lean counterexamples live in [Witnesses.lean](Papers/arxiv_2401_00367/Witnesses.lean).

### 1. Definition of Strictly Column Diagonally Dominant Matrix (`VO2.tex:236–241`)

* **Source statement (`VO2.tex:239`)**: Definition 3 writes strict column diagonal dominance as
  `|a_{ii}| \ge \sum_{j > i} |a_{ij}|` for all `i`, using a weak inequality (`\ge`) and restricting the sum to upper-triangular row indices `j > i` rather than `j \ne i` down column `i`.
* **Note**:
  1. Under the weak inequality `\ge`, singular matrices with positive diagonal entries satisfy the inequality yet are neither positive stable nor Volterra–Lyapunov stable (and balanced dominance in Note 1 fails).
  2. Restricting the summation to `j > i` omits entries on the opposite side of the diagonal, allowing arbitrarily large off-diagonal entries that violate standard column diagonal dominance.
* **Compiling counterexamples ([Witnesses.lean](Papers/arxiv_2401_00367/Witnesses.lean))**:
  * `Papers.arxiv_2401_00367.errata_def3_weak_ineq`: `A = Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]` has positive diagonal entries and satisfies `∑_{j > i} |A i j| ≤ |A i i|` and `∑_{j > i} |A j i| ≤ |A i i|` (as does `M = absEntrywise (A * 1) + absEntrywise (1 * Aᵀ)`), yet `A.det = 0`, `¬ IsPosStable A`, `¬ IsVolterraLyapunovStable A`, and `(A * 1 + 1 * Aᵀ).det = 0`.
  * `Papers.arxiv_2401_00367.errata_def3_index_gt`: `B = Matrix.of ![![(1 : ℝ), 3], ![0, 1]]` satisfies the strict upper-triangular inequality `∑_{j > i} |B j i| < |B i i|` for all `i`, yet fails both `Matrix.IsStrictlyColDiagDominant` and `Matrix.IsColDiagDominant`.
* **Formalized statement**: [Defs.lean](Papers/arxiv_2401_00367/Defs.lean) uses the standard strict column diagonal dominance predicate `Matrix.IsStrictlyColDiagDominant` (`|a_{jj}| > \sum_{i \ne j} |a_{ij}|`), under which Note 1 (`IsPosDiagBalancedDominant.isVolterraLyapunovStable`) holds unconditionally in [SquareTheory.lean](Papers/arxiv_2401_00367/SquareTheory.lean).

### 2. Weight Normalization and Scaling in the Proof of Lemma 3 (`VO2.tex:392–394`)

* **Source proof step (`VO2.tex:392–394`, proof of Lemma 3)**: The proof sets `\bar{k}_{ij} = \tilde{k}_{ij} / \tilde{k}_{i1}` (where `\tilde{k}_{ij} = \varepsilon_{ij} k_{ij}`) and sets `d_i = \tilde{k}_{i1}` in the squared-matrix expansion equation (`carefu`) to identify `(\sum \gamma_i [A]^m_{s_i}) D` with `A E K`.
* **Note**:
  1. When an active block `i \in J` has `\varepsilon_{i,1} = 0` while another channel `\varepsilon_{i,r} > 0` (`r > 1`), `\tilde{k}_{i,1} = 0`, so `\tilde{k}_{ij} / \tilde{k}_{i1}` divides by zero and `d_i = 0` fails positivity `D > 0`.
  2. Even when all `\tilde{k}_{ij} > 0`, summing the product weights `\gamma(\zeta) = \prod_{q=1}^m \bar{k}_{q,\zeta_q}` over all `\zeta_q` (`q \ne i`) introduces the product factor `\prod_{q \ne i} \sum_{r=1}^{p_q} \bar{k}_{qr}`; omitting this factor in `d_i` breaks the matrix equality `(\sum \gamma_\zeta [A]^m_\zeta) D = A E K`.
* **Compiling counterexamples ([Witnesses.lean](Papers/arxiv_2401_00367/Witnesses.lean))**:
  * `Papers.arxiv_2401_00367.errata_lem3_proof_zero_first_channel`: for `p = ![2, 1]`, `E = ![0, 1, 1]`, and `K = blockDiagOnes`, `IsActiveChannels` holds on `Finset.univ` while `\tilde{k}_{0,1} = 0`.
  * `Papers.arxiv_2401_00367.errata_lem3_proof_missing_factor`: for `p = ![2, 2]`, `A = Matrix.of ![![(1 : ℝ), 1, 0, 0], ![0, 0, 1, 1]]`, `E = 1`, `K = blockDiagOnes`, `\gamma = 1`, and `d = 1`, the `(0, 0)` entry of `(\sum \gamma_\zeta [A]^m_\zeta) D` equals `4` whereas `(A E K) 0 0 = 2`.
* **Amended proof**: In [NonSquareTheory.lean](Papers/arxiv_2401_00367/NonSquareTheory.lean) (`IsSimultaneousVolterraLyapunovStable.isNonSquareDStable`), each active block `i \in J` is normalized directly by its total block weight `S_i = \sum_{r=1}^{p_i} E_{i,r} > 0` (`w_{i,r} = E_{i,r} / S_i`, with unit dummy weight on inactive blocks `i \notin J`), yielding `\sum_\zeta \gamma_\zeta = 1` and exact agreement `[A E K]_J = [(\sum \gamma_\zeta [A]^m_\zeta)]_J \mathrm{diag}(S_J)`.

### 3. Normal Matrices and the Off-Diagonal Nonnegative Class `\mathbb{F}` (`VO2.tex:435–437`)

* **Source statement (`VO2.tex:436`, Lemma 4)**: Lemma 4 (citing Cross, 1978) states: *"For normal matrices and in the class `\mathbb{F} = \{A : a_{ij} \ge 0 \text{ for all } i \ne j\}`, D-stability and Volterra-Lyapunoc stability are all equivalent to stability."*
* **Note**:
  1. Under the union reading modeled on Cross (1978) (applying separately to normal matrices and to matrices in `\mathbb{F}`), the claim fails on `\mathbb{F}` under the paper's positive-stability convention (`Re(\sigma(A)) > 0`, i.e., `IsPosStable`): a `3 × 3` Metzler matrix can be positive stable without being D-stable or Volterra–Lyapunov stable. (Cross, 1978 proved the corresponding equivalence for Hurwitz stability `Re(\sigma(A)) < 0` on `\mathbb{F}`, or equivalently for positive stability on Z-matrices where `-A \in \mathbb{F}`.)
  2. Under the intersection reading (`IsStarNormal A ∧ A.IsMetzler`), `IsMetzler` is superfluous because normality plus positive stability alone implies `A + Aᵀ > 0` (`IsPosStable.posDef_add_transpose_of_isStarNormal`).
* **Compiling counterexample ([Witnesses.lean](Papers/arxiv_2401_00367/Witnesses.lean))**:
  * `Papers.arxiv_2401_00367.errata_lem4_metzler_posStable_not_dStable`: `A = Matrix.of ![![(-1 / 2 : ℝ), 7 / 2, 0], ![0, 2, 1], ![1, 0, 2]]` satisfies `A.IsMetzler` and `IsPosStable A` (characteristic polynomial `(X - 3)(X^2 - \frac{1}{2}X + \frac{1}{2})` with eigenvalues `3` and `(1 \pm i\sqrt{7})/4`), yet `Matrix.diagonal ![10, 1, 1] * A` has a negative real eigenvalue in `[-1, 0)`, so `¬ IsDStable A` and `¬ IsVolterraLyapunovStable A`.
* **Repaired/generalized statements**: [SquareTheory.lean](Papers/arxiv_2401_00367/SquareTheory.lean) proves the full equivalence for arbitrary normal real matrices (`normal_tfae`) and families of normal real matrices (`normal_family_tfae`) without requiring `IsMetzler`.

### 4. Existential vs. Universal Phrasing in Theorem 2 (`VO2.tex:446–457`)

* **Source statement (`VO2.tex:447`, Theorem 2)**: Theorem 2 opens with *"If any of the `m`-th-order squared matrices of `A \in \mathbb{R}^{m \times n}` is a normal matrix and in the class `\mathbb{F}`, and also D-stable matrix..."*
* **Note**: Read literally with an existential quantifier ("if at least one squared matrix satisfies the hypotheses"), the conclusion is false because inactive or vanishing alternative channels in an active scaling `E` can force `A E K` to be singular even when one squared matrix is the identity. (The proof at `VO2.tex:456` invokes Lemma 5 across all squared matrices, confirming the universal reading *"every `m`-order squared matrix"*.)
* **Compiling counterexample ([Witnesses.lean](Papers/arxiv_2401_00367/Witnesses.lean))**:
  * `Papers.arxiv_2401_00367.errata_thm2_existential_any_counterexample`: for `p = ![2, 1]` and `A = Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 1]]`, the squared matrix for `ζ = (0, 0)` equals `1` (normal, Metzler, and D-stable), yet with `E = ![0, 1, 1]` and `J = Finset.univ`, column `0` of `A * Matrix.diagonal E * K` vanishes for every block-diagonal `K` (real or complex), giving a counterexample to both `∃ K, IsNonSquareDStable` and `∃ K, IsNonSquareDStableComplex`.
* **Repaired/generalized statements**: [NonSquareTheory.lean](Papers/arxiv_2401_00367/NonSquareTheory.lean) formalizes the universal statement in `theorem2_normal_isPosStable` and `theorem2_normal_isDStable` (and their `_exists` forms), generalized without the redundant off-diagonal sign condition.

### 5. Quantifier Scope of Integral Gain Threshold `ε₀` in Theorem 1 (`VO2.tex:149–158`)

* **Source statement (`VO2.tex:150–157`, Theorem 1)**: Theorem 1 assumes a block-diagonal gain `K` satisfying `Re{σ_i([A E K]_j)} > 0` *"for all non-negative diagonal matrices `E ∈ ℝ^{n × n}`"* (unbounded) and concludes that the non-square plant achieves Decentralized Unconditional Stability under distributed integral control.
* **Note**:
  1. Over all unbounded nonnegative diagonal scalings `E ≥ 0`, no single uniform integral gain threshold `ε₀ > 0` can stabilize the closed-loop system simultaneously for every `E`: even for a `1 × 1` Hurwitz plant `(F, G, C, D) = (-1, 1, 2, -1)` with `A = 1` and `K = 1`, the closed-loop trace is `-1 + ε E`, so any putative `ε₀ > 0` fails at `E = 2 / ε₀`, `ε = ε₀ / 2`.
  2. When `(E, J)` is restricted to a compact active parameter set—for instance, `0 ≤ E_r ≤ M` with an active-loop floor `∃ r, δ ≤ E_{i,r}` (`δ > 0`) on each `i ∈ J`, or discrete `{0, 1}` loop failures—a single uniform threshold `ε₀ > 0` does exist.
* **Compiling counterexample ([Witnesses.lean](Papers/arxiv_2401_00367/Witnesses.lean))**:
  * `Papers.arxiv_2401_00367.errata_thm1_unbounded_uniform_counterexample`: constructs the `1 × 1` Hurwitz plant above with `steadyStateGain F G C D = 1`, proving both `IsNonSquareDStable` and `IsNonSquareDStableComplex`, while disproving the existence of a uniform `ε₀ > 0` over all unbounded `E ≥ 0` (yielding purely imaginary closed-loop eigenvalues `±i`).
* **Formalized statements ([DUS.lean](Papers/arxiv_2401_00367/DUS.lean))**:
  * `theorem1_dus` and `theorem1_dus_complex` formalize the pointwise-in-`(E, J)` threshold `∃ ε₀ > 0` across all unbounded `E ≥ 0` and active `J`.
  * `dus_stabilization_uniform_of_compact`, `dus_stabilization_uniform_of_compact_complex`, `theorem1_dus_uniform`, `theorem1_dus_uniform_complex`, `theorem1_dus_uniform_zero_one`, and `theorem1_dus_uniform_zero_one_complex` formalize the single uniform `ε₀ > 0` across compact parameter sets, bounded active-channel regimes `(δ, M)`, and `{0, 1}` loop failures.

## Source & Attribution

- **Title**: *Special Stable Matrices and Their Non-square Counterpart*
- **Author(s)**: Steven W. Su
- **Copyright**: Copyright © 2023–2024 Steven W. Su (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00367 (`arXiv:2401.00367v1`); arXiv math.OC (2024; submitted 2023-12-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Steven W. Su's preprint *Special Stable Matrices and Their Non-square Counterpart* (`arXiv:2401.00367`, `VO2.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Decentralized Unconditional Stability (`DUS.lean`)**: Formalizes Theorem 1 for proper, asymptotically stable finite-dimensional linear time-invariant plants `(F, G, C, D)` under distributed integral feedback (`closedLoopPlant`, `closedLoopPlantComplex`), proved via compactness and Schur-complement transfer-function convergence as the integral gain `ε → 0⁺` for both real and complex block-diagonal gain matrices `K` (both pointwise in `(E, J)` over unbounded `E ≥ 0` and uniformly over compact active-channel sets and `{0, 1}` loop failures).
- **Square-Matrix Stability Theory (`SquareTheory.lean`)**: Proves principal-submatrix and positive diagonal scaling inheritance for Volterra–Lyapunov stability and D-stability (Lemma 1), sufficiency of positive diagonally balanced dominance (Definition 4 and Note 1), and equivalence of positive stability, D-stability, and individual/simultaneous Volterra–Lyapunov stability for real normal matrices and families (generalizing Lemmas 4 and 5 by dropping the superfluous off-diagonal sign assumption).
- **Non-Square Extensions & Single-Redundant-Channel Theorem (`NonSquareTheory.lean`)**: Formalizes the card-betting payoff lemma (Lemma 2), proves that simultaneous Volterra–Lyapunov stability implies the non-square D-stability-like condition with uniform block-diagonal gain `blockDiagOnes` (Lemma 3, avoiding division by zero-gain channels and restoring missing block-sum factors), proves Theorem 2 for families of normal positive-stable or D-stable squared matrices, and proves Conjecture 1 unconditionally whenever at most one output group has redundant input channels (as well as for `m = 1` and square partitions `∀ i, p i = 1`).
- **Conjecture 1 (`Defs.lean`)**: Formalizes Conjecture 1 in full generality as the `Prop` predicate `IndividualVolterraLyapunovConjecture` (left open in general).
- **Witnesses & Source Discrepancy Counterexamples (`Witnesses.lean`)**: Exhibits a non-degenerate `2 × 3` coupled Hurwitz plant witness satisfying all hypotheses simultaneously, a non-symmetric normal `2 × 2` matrix, a `2 × 3` single-redundant-channel matrix separating individual from simultaneous Volterra–Lyapunov stability, and compiling counterexamples for the five source discrepancies documented in `## Formalization Notes`.

## Module Structure

| File | Role |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2401_00367/Defs.lean) | Core definitions: square/non-square stability, block partitions, squared matrices, Conjecture 1, steady-state gain, closed-loop plant |
| [SquareTheory.lean](Papers/arxiv_2401_00367/SquareTheory.lean) | Lemma 1, Note 1 (square), and generalized Lemmas 4–5 (normal matrices and families) |
| [DUS.lean](Papers/arxiv_2401_00367/DUS.lean) | Complex stability predicates, closed-loop Schur-complement argument, and Theorem 1 (DUS, pointwise and uniform) |
| [NonSquareTheory.lean](Papers/arxiv_2401_00367/NonSquareTheory.lean) | Lemma 2 (card-betting payoffs), Lemma 3, Theorem 2 (universal reading), and single-redundant-channel theorem |
| [Witnesses.lean](Papers/arxiv_2401_00367/Witnesses.lean) | Concrete `2 × 3` / `Fin 2` non-vacuity and separation witnesses and compiling `## Formalization Notes` counterexamples |

## Source-to-Declaration Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2401_00367`:

| Source (`VO2.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Theorem 1, Eq. `(1)` | `steadyStateGain`, `closedLoopPlant`, `closedLoopPlantComplex`, `dus_stabilization_of_isPosStable`, `dus_stabilization_of_isPosStable_complex`, `dus_stabilization_uniform_of_compact`, `dus_stabilization_uniform_of_compact_complex`, `theorem1_dus`, `theorem1_dus_complex`, `theorem1_dus_uniform`, `theorem1_dus_uniform_complex`, `theorem1_dus_uniform_zero_one`, `theorem1_dus_uniform_zero_one_complex` |
| Eqs. `(2)`–`(4)`, Def. 1 (Squared Matrices) | `blockEquiv`, `blockDiagMatrix`, `IsBlockDiag`, `blockDiagOnes`, `IsActiveChannels`, `squaredMatrix` |
| Def. 2 (Cross, 1978) | `IsPosStable`, `IsDStable`, `IsVolterraLyapunovStable` |
| Defs. 3–4 (Kushel, 2021) | `absEntrywise`, `IsStrictlyColDiagBalancedDominant`, `IsPosDiagBalancedDominant` |
| Lemma 1 | `IsVolterraLyapunovStable.principalSubmatrix`, `IsVolterraLyapunovStable.principalSubmatrix_mul_diagonal_isPosStable`, `IsVolterraLyapunovStable.principalSubmatrix_isDStable`, `IsVolterraLyapunovStable.submatrix_injective_isDStable` |
| Defs. 5–7 | `IsIndividualVolterraLyapunovStable`, `IsSimultaneousVolterraLyapunovStable`, `IsSimultaneousPosDiagBalancedDominant` |
| Note 1 (`VO2.tex:273–275`) | `IsPosDiagBalancedDominant.isVolterraLyapunovStable`, `IsSimultaneousPosDiagBalancedDominant.isSimultaneousVolterraLyapunovStable` |
| Lemma 2 | `cardBettingPayoff`, `eq_cardBettingPayoff_of_conditions`, `cardRecordedPayoff`, `cardRecordedPayoff_ratio`, `cardRecordedPayoff_div_eq`, `sum_prod_smul_squaredMatrix_apply` |
| Lemma 3 | `isVolterraLyapunovStable_sum_smul`, `IsSimultaneousVolterraLyapunovStable.isNonSquareDStable`, `IsSimultaneousVolterraLyapunovStable.exists_isNonSquareDStable`, `IsSimultaneousPosDiagBalancedDominant.isNonSquareDStable` |
| Lemmas 4–5 | `IsPosStable.posDef_add_transpose_of_isStarNormal`, `IsPosStable.isVolterraLyapunovStable_of_isStarNormal`, `normal_tfae`, `normal_family_isSimultaneousVolterraLyapunovStable`, `normal_family_tfae` |
| Theorem 2 | `theorem2_normal_isPosStable`, `theorem2_normal_isPosStable_exists`, `theorem2_normal_isDStable`, `theorem2_normal_isDStable_exists` |
| Conjecture 1 (`VO2.tex:459–468`) | `IsNonSquareDStable`, `IndividualVolterraLyapunovConjecture` |
| Note after Conjecture 1 (`VO2.tex:470–472`) | `singleRedundantChannel_isNonSquareDStable`, `singleRedundantChannel_conjecture_holds`, `conjecture1_of_m_eq_one`, `conjecture1_of_all_p_eq_one` |

## Verification

From the repository root, the full formalization builds and passes linter, module-system, and axiom checks (under standard Lean axioms) via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2401_00367.Defs Papers.arxiv_2401_00367.SquareTheory Papers.arxiv_2401_00367.DUS Papers.arxiv_2401_00367.NonSquareTheory Papers.arxiv_2401_00367.Witnesses
lake exe axioms --module Papers.arxiv_2401_00367.Defs --module Papers.arxiv_2401_00367.SquareTheory --module Papers.arxiv_2401_00367.DUS --module Papers.arxiv_2401_00367.NonSquareTheory --module Papers.arxiv_2401_00367.Witnesses
```
