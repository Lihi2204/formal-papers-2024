# Unlabeled Sensing Using Rank-One Moment Matrix Completion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hao Liang, Jingyu Lu, Manolis C. Tsakiris, and Lihong
Zhi, *Unlabeled Sensing Using Rank-One Moment Matrix Completion* (`arXiv:2405.16407v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 1, Example 1 (`arxiv.tex` in `arXiv:2405.16407v1`)**:
   - **Printed statement**: With `A* = [[1, 2], [4, 3], [0, -2], [-2, 0]]` and `y* = (-5, -10, 2, 4)`, the displayed system lists `q_4(x) = 16 x_1^3 x_2 + 44 x_1^2 x_2^2 + 24 x_1 x_2^3 - 400`.
   - **Note**: Under the paper's definition `q_k(x) = p_k(A* x) - p_k(y*)` where `p_k(y) = ∑_{i=1}^4 y_i^k`, the fourth power-sum polynomial is
     `q_4(x) = 273 x_1^4 + 776 x_1^3 x_2 + 888 x_1^2 x_2^2 + 464 x_1 x_2^3 + 113 x_2^4 - 10897`,
     whereas the printed expression `16 x_1^3 x_2 + 44 x_1^2 x_2^2 + 24 x_1 x_2^3 - 400` equals the fourth elementary symmetric difference `e_4(A* x) - e_4(y*)`. Both `Q_4` and the system with the printed polynomial share the unique real solution `ξ* = (-1, -2)`.
   - **Formalized witnesses & repair**:
     - Exact power-sum formula: `Papers.arxiv_2405_16407.ex1_q4_eq`.
     - Discrepancy witness at `x = (1, 0)`: `Papers.arxiv_2405_16407.ex1_q4_paper_formula_ne` (`eval ![1, 0] (uspPoly ex1A ex1y 4) ≠ eval ![1, 0] ex1PaperQ4`).
     - Uniqueness of `(-1, -2)` for both `Q_4` and the printed polynomial: `Papers.arxiv_2405_16407.ex1_Q4_unique` and `Papers.arxiv_2405_16407.ex1_Q4_paper_unique`.

2. **Section 3, Theorem 3 (`arxiv.tex` in `arXiv:2405.16407v1`)**:
   - **Printed statement**: Theorem 3 states a 1-to-1 correspondence `V_ℝ(I) → Opt(I)`, `v ↦ y_t^{δ_v}`, under the hypotheses `V_ℝ(I) ≠ ∅` and `t ≥ d` (where `d = max_j ⌈deg(g_j)/2⌉`).
   - **Note**: In the degenerate case `I = ⟨0⟩` (`g_j = 0` for all `j`), `t = 0`, and `n ≥ 1`, one has `d = 0 ≤ t`, while `y_0^{δ_v} = (1)` is a 1-tuple independent of `v ∈ ℝ^n`, collapsing `V_ℝ(I) = ℝ^n` to `{(1)}` so the map `v ↦ y_0^{δ_v}` is not injective.
   - **Formalized repair**: `Papers.arxiv_2405_16407.zeroLocus_equiv_optI` adds the explicit non-degeneracy hypothesis `ht1 : 1 ≤ t ∨ n = 0`, which is automatically discharged whenever `I ≠ ⊥` (`zeroLocus_equiv_optI_of_ne_bot`) or `V_ℝ(I)` is finite (`zeroLocus_equiv_optI_of_finite`, `unique_optI_of_unique_zeroLocus`).

## Source & Attribution

- **Title**: *Unlabeled Sensing Using Rank-One Moment Matrix Completion*
- **Author(s)**: Hao Liang, Jingyu Lu, Manolis C. Tsakiris, Lihong Zhi
- **Copyright**: Copyright © 2024 Hao Liang, Jingyu Lu, Manolis C. Tsakiris, Lihong Zhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16407 (`arXiv:2405.16407v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source work and this adapted formalization are provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2405.16407v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled formal definitions, examples, lemmas, propositions, and theorems from
`arxiv.tex` (`arXiv:2405.16407v1`, Sections 1, 2, and 3) are
formalized without `sorry`, custom axioms, or megatheorems:

- **Section 1 (Unlabeled sensing & power-sum polynomial systems)**: `IsUSPSolution`, `uspPoly`,
  `IsPowerSumSolution`, `isPowerSumSolution_of_isUSPSolution`, and the running `4 × 2` example
  (`ex1A`, `ex1y`, `ex1_Q3_unique`, `ex1_Q4_unique`, `ex1_Q2_sols`, `ex1_eta_not_isUSPSolution`;
  plus `ex1PaperQ4`, `ex1_q4_paper_formula_ne`, and `ex1_Q4_paper_unique` documenting the printed
  `q_4` discrepancy in `## Formalization Notes`).
- **Section 2 (Generic birationality of `f` and `g`, determinantal geometry, and `n!` fibers)**:
  - Function-field algebraic degree proofs of `[K(A, x) : K(A, p₁(Ax), ..., pₙ(Ax))] = n!`,
    `K(A, p₁(Ax), ..., pₘ(Ax)) = K(A, x)` (`m ≥ n + 1`),
    `[K(A, p₁(Ax), ..., p_{n+1}(Ax)) : K(A, p₁(Ax), ..., pₙ(Ax))] = n!`, and
    `K(A, p₁(Ax), ..., p_{n+1}(Ax)) = K(A, x)` (`fieldKAp_n_succ_eq_top`).
  - Explicit birational inverse denominators, Zariski-open bijection `U₁ ≃ U₂`, and unique
    recovery for `Q_{n+1}` (Theorem 1 and its Remark: `fMap_birational_open_locus`,
    `fMap_open_bijection_and_remark`, `exists_open_locus_unique_recovery`).
  - Determinantal geometry of `D_{n+1}(A | y)` (`mem_detVariety_iff_zeroLocus_determinantalIdeal`,
    `zariskiClosure_isClosed_detVariety`, `detVariety_irreducible`), equivariant union `X`
    (`zariskiClosure_isClosed_unionDetVariety`), sample loci `S₀`, `S₁`, `S`, open loci `W₁`, `W`,
    Zariski-density equalities (`zariskiClosure_sampleS0_eq_univ`,
    `zariskiClosure_sampleS1_eq_detVariety`, `zariskiClosure_openLocusW1_eq_detVariety`,
    `zariskiClosure_sampleS_eq_unionDetVariety`, `zariskiClosure_openLocusW_eq_unionDetVariety`,
    `zariskiClosure_betaMap_openLocusW1_eq_range_gMap`), Lemma 1 (`alphaMap_bijOn_S0_S1`),
    Lemma 2 (`betaMap_fiber_singleton_of_mem_W1`, `preimage_image_betaMap_inter_detVariety`,
    `betaMap_bijOn_W1`), Remark 2 in Section 2.1 (`unique_perm_and_vec_of_mem_W`,
    `isPowerSumSolution_m_iff_of_mem_openLocusW`), closedness of `β(D_{n+1}(A | y))`
    (`betaMap_detVariety_eq_zariskiClosure`), and Theorem 2 (`gMap_birational_open_locus`,
    `gMap_bijOn_open_locus`).
  - Projection morphisms `γ` and `δ` (`gammaMap`, `deltaMap`), open-locus birational bijection of
    `γ` (`gammaMap_open_bijection`), generic `n!`-point fibers of `δ`, `Q_n`, and `δ ∘ γ ∘ g`
    (`delta_gamma_g_generic_fiber_card_eq_factorial`), and optimality of Tsakiris's `n!` bound for
    `Q_n` alongside unique USP recovery (`generic_usp_qn_card_eq_factorial_and_unique_usp`).
  - Note on proof technique: for `[K(A, p₁(Ax), ..., p_{n+1}(Ax)): K(A, p₁(Ax), ..., pₙ(Ax))] =
    n!`, Section 2.2 of the paper outlines an argument via a projective homogeneous resultant; this
    formalization proves the exact extension degree and field equality via coordinate-by-coordinate
    Zariski specialization (`A_{n, k} = 0` for `k ≥ n + 1`) and function-field transcendence
    arguments over arbitrary characteristic-zero fields `K`.
- **Section 3 (Rank-one moment matrix completion)**:
  - Truncated moment sequences (`TruncMomentSeq n t`), truncated moment matrices
    (`truncMomentMatrix`), localizing matrices (`truncLocalizingMatrix`), feasibility set
    (`KTReal`), and rank-minimization optimal set (`OptI`).
  - Bijection `MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range g)) ≃ OptI g t` for
    `systemHalfDegree g ≤ t` (`zeroLocus_equiv_optI`, `zeroLocus_equiv_optI_of_ne_bot`,
    `zeroLocus_equiv_optI_of_finite`), including uniqueness and direct coordinate recovery
    (`unique_optI_of_unique_zeroLocus`), the nuclear-norm SDP trace formulation
    (`sdpTraceObjective`, `one_le_sdpTraceObjective_of_mem_KTReal`), minimum relaxation order bound
    (`systemHalfDegree_uspPoly_le`), and end-to-end generic unlabeled sensing recovery
    (`usp_powerSum_unique_and_moment_recovery`, `usp_powerSum_minOrder_moment_recovery`).
- **Section 4 (Numerical experiments)**: empirical timing/accuracy tables and numerical SDP
  heuristic procedures (`Algorithms 1–3`) are outside the formal theorem/proof scope, except for the
  minimum relaxation order sufficiency `t ≥ ⌈(n + 1) / 2⌉` established in
  `systemHalfDegree_uspPoly_le` and `usp_powerSum_minOrder_moment_recovery`.

## Module Structure

| Module | Contents | Source correspondence |
|---|---|---|
| [`Papers.arxiv_2405_16407.PowerSumSystem`](Papers/arxiv_2405_16407/PowerSumSystem.lean) | `IsUSPSolution`, `uspPoly`, `IsPowerSumSolution`, running `4 × 2` example | Section 1 (System `Q_{n+1}`, Example 1) |
| [`Papers.arxiv_2405_16407.GenericAlgebra`](Papers/arxiv_2405_16407/GenericAlgebra.lean) | Generic polynomial/function fields `K(A, p₁(Ax), ..., pᵣ(Ax))`, algebraic independence, `n!` upper bound, `fieldKAp_m_eq_top` | Section 2 & Lemma 4 of Tsakiris (2020) |
| [`Papers.arxiv_2405_16407.ExactDegree`](Papers/arxiv_2405_16407/ExactDegree.lean) | Exact degree `[K(A, x) : K(A, p₁(Ax), ..., pₙ(Ax))] = n!` (`n ≤ m`) | Section 2.2 first degree identity |
| [`Papers.arxiv_2405_16407.Birationality`](Papers/arxiv_2405_16407/Birationality.lean) | Exact degree `[K(A, p₁(Ax), ..., p_{n+1}(Ax)) : K(A, p₁(Ax), ..., pₙ(Ax))] = n!`, `fieldKAp_n_succ_eq_top`, rational inverse polynomials | Section 2.2 second degree identity & Theorem 1 |
| [`Papers.arxiv_2405_16407.DeterminantalGeometry`](Papers/arxiv_2405_16407/DeterminantalGeometry.lean) | `detVariety`, `unionDetVariety`, `sampleS0`/`sampleS1`/`sampleS`, `openLocusW1`/`openLocusW`, Lemmas 1–2, Remark 2, Theorem 2 | Section 2.1 (Lemmas 1–2, Remark 2, Theorem 2) |
| [`Papers.arxiv_2405_16407.ZariskiGeometry`](Papers/arxiv_2405_16407/ZariskiGeometry.lean) | Zariski irreducibility of `detVariety` and Zariski-closure density of `S₀`, `S₁`, `W₁`, `S`, `W`, and `β(W₁)` | Section 2.1 (Lemmas 1–2, Remark 2) |
| [`Papers.arxiv_2405_16407.SymmetricOrbits`](Papers/arxiv_2405_16407/SymmetricOrbits.lean) | Closedness of `β(D_{n+1}(A \mid y))`, morphisms `gammaMap`/`deltaMap`, open-locus bijection of `γ` | Sections 2.1–2.2 (Morphisms `γ` and `δ`) |
| [`Papers.arxiv_2405_16407.GenericFiber`](Papers/arxiv_2405_16407/GenericFiber.lean) | Generic `n!`-point fibers of `δ`, `Q_n`, and `δ ∘ γ ∘ g`; optimality of `n!` bound & unique USP solution | Section 2.2 (Morphism `δ`, Remark 3) |
| [`Papers.arxiv_2405_16407.MomentMatrixCompletion`](Papers/arxiv_2405_16407/MomentMatrixCompletion.lean) | `TruncMomentSeq`, `truncMomentMatrix`, `truncLocalizingMatrix`, `KTReal`, `OptI`, `zeroLocus_equiv_optI`, `unique_optI_of_unique_zeroLocus` | Section 3 (Propositions 1–2, Theorem 3) |
| [`Papers.arxiv_2405_16407.GenericRecovery`](Papers/arxiv_2405_16407/GenericRecovery.lean) | `fMap_birational_open_locus`, `fMap_open_bijection_and_remark`, `exists_open_locus_unique_recovery`, `usp_powerSum_minOrder_moment_recovery` | Theorem 1, Remark following Theorem 1, & Section 3 end-to-end recovery |
| [`Papers.arxiv_2405_16407`](Papers/arxiv_2405_16407/) | Top-level re-export umbrella | — |
