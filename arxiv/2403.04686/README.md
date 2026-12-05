# Alternative Method for Estimating Betti Numbers (`arXiv:2403.04686`)

Lean 4 (`v4.36.0`) formalization of Nhat A. Nghiem, *Alternative Method for Estimating Betti
Numbers* (`arXiv:2403.04686`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

All six formal statements in `main.tex` — Lemmas 1–3 (block
encoding of density matrices, trace estimation via quantum amplitude estimation, and tensor
products of block encodings) and Theorems 1–3 (linear-system perturbation bound, `k`-th Betti
number estimation, and normalized `k`-th Betti number estimation) — are formalized end-to-end on
genuine Vietoris–Rips simplicial complexes, combinatorial Hodge Laplacians, and unitary quantum
circuits/operators. Minor statement repairs in Theorem 1 and the intermediate perturbation algebra,
as well as a formal disproof of the prose complement-graph interpretation (`main.tex:245–250`), are
documented with compiling witnesses in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Alternative Method for Estimating Betti Numbers*
- **Author(s)**: Nhat A. Nghiem
- **Copyright**: Copyright © 2024 Nhat A. Nghiem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04686 (`arXiv:2403.04686`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules and Upstream Reuse

All declarations live in `namespace Papers.arxiv_2403_04686` and are re-exported by
`Papers/arxiv_2403_04686.lean`. The formalization directly reuses upstream `Mathlib`, `TauCeti`,
and `CslibFrontier` carriers:

- `AbstractSimplicialComplex` (`Mathlib.AlgebraicTopology.SimplicialComplex.Basic`)
- `ContinuousLinearMap.hodgeLaplacian` (`TauCeti.Analysis.InnerProductSpace.HodgeLaplacian`)
- `TauCeti.conditionNumber` (`TauCeti.Analysis.Normed.Ring.StableSequence`)
- `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`,
  `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.prodState`, `Cslib.Quantum.qft`,
  and `Cslib.Quantum.Circuit` (`CslibFrontier.Foundations.Quantum.*`,
  `CslibFrontier.Computability.Circuit.Quantum.*`)
- `Matrix.toEuclideanCLM` and `Matrix.IsHermitian.eigenvectorBasis`
  (`Mathlib.Analysis.CStarAlgebra.Matrix`, `Mathlib.Analysis.Matrix.Spectrum`)

Module breakdown:

- `Papers/arxiv_2403_04686/SimplicialHodge.lean`: Proximity graphs, clique complexes, Vietoris–Rips
  complexes, oriented boundary operators (`∂_k ∘ ∂_{k+1} = 0`), combinatorial Hodge Laplacian
  `Δ_k`, the Combinatorial Hodge Theorem (`β_k = dim ker Δ_k`), effective Hodge condition number
  `κ`, and concrete homology calculations on the unit-square 4-cycle `C_4` and `K_2 ⊔ K_1`.
- `Papers/arxiv_2403_04686/BlockEncoding.lean`: Exact unitary block encodings (`IsBlockEncoding`),
  explicit block encodings for `|p₀⟩⟨p₀|`, `I`, and `2 × 2` real diagonal contractions, Lemma 1
  (matrix and `Cslib.Quantum.Circuit` realization of exact gate count `2 T_U + log₂ n`), and
  Lemma 3 (`m`-fold matrix and binary `Cslib.Quantum.Circuit` tensor product block encodings).
- `Papers/arxiv_2403_04686/HadamardTest.lean`: Dirichlet kernel analysis, the sharp
  Brassard–Høyer–Mosca–Tapp (BHMT) `8 / π²` lower bound, and the Hadamard-test unitary for
  `Re(Tr(A ρ))`.
- `Papers/arxiv_2403_04686/AmplitudeEstimation.lean`: BHMT quantum amplitude estimation built on
  `Cslib.Quantum.qft` and Lemma 2 (`lemma_rall`, `lemma_rall_hermitian`).
- `Papers/arxiv_2403_04686/LinearSystemPerturbation.lean`: Theorem 1 (Trefethen–Bau perturbation
  bound via `TauCeti.conditionNumber`), exact RHS error propagation, `O(C_{k,n})` scaling of
  `‖A⁻¹‖`, and compiling counterexamples for the source notes below.
- `Papers/arxiv_2403_04686/AlgorithmState.lean`: Exact zero-eigenvalue-resolving phase-estimation
  specification `IsZeroEigenResolventPE` and constructive realization `idealPhaseEstimationUnitary`,
  proof of Eq. (`eqn: p0`) `p_0 = β_k / |S_k|`, explicit purification unitary `U_ρ` preparing
  `|φ₂⟩` and `ρ = Tr_B |φ₂⟩⟨φ₂|` (Eqs. `eqn: 7`, `eqn: 8`, `eqn: rho`), trace identity
  (`main.tex:151–153`), `2 × 2` linear systems (Eq. `eqn: 14` and `main.tex:273–287`), and formal
  refutations of the prose complement-graph claim.
- `Papers/arxiv_2403_04686/MainTheorems.lean`: Theorems 2 and 3 (both general observable and
  canonical observable forms) and unconditional joint non-vacuity witness on the unit square
  `C_4 ⊂ ℝ²` (`unitSquare_nonvacuity_witness`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2403_04686.*`) |
| :--- | :--- |
| Eq. (`eqn: p0`, L103) `p_0 = β_k / |S_k|` | `lgzZeroPhaseProb_eq_normalized_betti` |
| Eqs. (`eqn: 7`–`eqn: rho`, L110–122) | `purificationUnitary_prepares_phi2`, `rhoState_eq`, `isDensityMatrix_rhoState` |
| Lemma 1 (`lemma: improveddme`, L125–128) | `lemma_improveddme`, `lemma_improveddme_circuit`, `rhoState_has_blockEncoding` |
| Lemma 2 (`lemma: rall`, L130–137) | `lemma_rall`, `lemma_rall_hermitian`, `qae_success_prob_ge`, `hadamardTest_prob_false` |
| Lemma 3 (L139–141) | `lemma_camps_tensor_blockEncoding`, `isBlockEncoding_tensor₂`, `lemma_camps_tensor_circuit` |
| Trace identity & Eq. (`eqn: 14`, L151–181) | `trace_obs_mul_rhoState`, `betti_linear_system_eq`, `normalized_betti_linear_system_eq` |
| Theorem 1 (`thm: bound`, L184–191) | `thm_bound`, `thm_bound_matrix_euclidean` |
| RHS error propagation & `‖A⁻¹‖` scaling (L210–230) | `norm_sub_le_inv_mul_rhs`, `betti_coord_error_le`, `norm_inv_scaled_clm` |
| Theorem 2 (`thm: thm`, L231–238) | `thm_betti_estimation`, `thm_betti_estimation_general` |
| Theorem 3 (Normalized Betti, L289–292) | `thm_normalized_betti_estimation`, `thm_normalized_betti_estimation_general` |
| Non-degenerate joint witness | `unitSquare_nonvacuity_witness` |

## Formalization Notes

1. **Strict perturbation hypothesis in Theorem 1 (`main.tex:186`, `arXiv:2403.04686`):**
   Theorem 1 writes the non-strict inequality `‖A₁ - A₂‖ ≤ 1 / ‖A₁⁻¹‖` and
   omits `x₁ ≠ 0`. At equality `‖A₁ - A₂‖ = 1 / ‖A₁⁻¹‖`, the perturbed operator `A₂` can become
   singular and the denominator `1 - κ ‖A₂ - A₁‖ / ‖A₁‖` vanishes
   (`Papers.arxiv_2403_04686.thm_bound_equality_counterexample`). Strengthening `≤` to strict
   `<` together with `x₁ ≠ 0` yields the standard Trefethen–Bau perturbation bound
   (`Papers.arxiv_2403_04686.thm_bound`).

2. **Intermediate norm ratio and inverse-norm notation (`main.tex:202, 218–230`, `arXiv:2403.04686`):**
   In the derivation of the RHS-only perturbation bound `‖X₂ - X₁‖ ≤ ‖A⁻¹‖ ‖Y₂ - Y₁‖`
   (`main.tex:210`, proved directly as `Papers.arxiv_2403_04686.norm_sub_le_inv_mul_rhs`),
   the intermediate step `‖X₁‖ / ‖Y₁‖ ≤ 1 / ‖A‖` (`main.tex:202`) has a reversed inequality sign
   relative to `‖Y₁‖ = ‖A X₁‖ ≤ ‖A‖ ‖X₁‖` (`Papers.arxiv_2403_04686.eq_202_ratio_bound_counterexample`),
   and `main.tex:218–230` prints `‖A‖⁻¹` where `‖A⁻¹‖` (the reciprocal smallest singular value) is
   intended (`Papers.arxiv_2403_04686.eq_218_inv_norm_typo_counterexample`). Replacing `‖A‖⁻¹` by
   `‖A⁻¹‖` leaves the `O(C_{k,n})` scaling and all downstream theorems intact
   (`Papers.arxiv_2403_04686.betti_coord_error_le`, `Papers.arxiv_2403_04686.norm_inv_scaled_clm`).

3. **Prose complement-graph interpretation (`main.tex:245–250` and Abstract, `arXiv:2403.04686`):**
   The prose discussion following Theorem 2 interprets the second variable `p_1` of Eq. (`eqn: 14`)
   as the `k`-th Betti number of the complement graph `Gᶜ`. Two mathematical obstructions prevent
   this identification:
   - For `k ≥ 2`, the non-`k`-simplices of `cliqueComplex G` do not coincide with the `k`-simplices
     of `cliqueComplex Gᶜ`: on `n = 3` vertices with the 1-edge graph `K_2 ⊔ K_1`, `{0, 1, 2}` is a
     non-2-simplex of `G` while `Gᶜ = P_3` has no 2-simplices
     (`Papers.arxiv_2403_04686.complement_nonSimplices_ne_complGraph_simplices`).
   - Because `U_PE` performs phase estimation of the original complex's Hodge Laplacian `Δ_k(G)`
     (which acts as zero outside `S_k(G)`), `p_1` equals the non-simplex count `C_{k,n} - |S_k(G)|`
     (`Papers.arxiv_2403_04686.p1_eq_card_compl_of_idealPE`). Even at `k = 1` (where non-edges of
     `G` equal edges of `Gᶜ`), for `G = K_2 ⊔ K_1` we obtain `p_1 = 2 ≠ 0 = β_1(Gᶜ)`
     (`Papers.arxiv_2403_04686.p1_ne_bettiNumber_complement_graph`).

   Neither Theorem 2 nor Theorem 3 relies on this interpretation of `p_1`; `p_1` enters Eq. (14)
   solely as an eliminated auxiliary unknown.
