# Solving The Travelling Salesman Problem Using A Single Qubit (`arXiv:2407.17207v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical framework, exact encoding equivalences,
combinatorial counts, and concrete Appendix TSP instances for *Solving The Travelling Salesman
Problem Using A Single Qubit* (`arXiv:2407.17207v1`). While the classical TSP-to-Brachistochrone
and single-qubit Bloch-sphere encoding equivalences (Sections 2.1–2.3 Steps I–III(a)),
routing-chart operator counts, and Appendix benchmark optima are formally proved under standard
Lean axioms, **key analytical claims of the paper's single-qubit superposition algorithm
(Section 2.3 Step III(b), `Eq. (12)` and `Eqs. EXK, MEQ`) and the `Fig. 5a` caption route are
formally refuted** (see [Refuted Analytical Claims](#refuted-analytical-claims) and
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Solving The Travelling Salesman Problem Using A Single Qubit*
- **Author(s)**: Kapil Goswami, Gagan Anekonda Veereshi, Peter Schmelcher, Rick Mukherjee
- **Copyright**: Copyright © 2024 Kapil Goswami, Gagan Anekonda Veereshi, Peter Schmelcher, Rick Mukherjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17207 (`arXiv:2407.17207v1`); DOI: https://doi.org/10.1088/2058-9565/ae1e9a
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All mathematical definitions, positive theorems, local repairs, and refutations in
`Papers.arxiv_2407_17207` are proved under standard Lean axioms, reusing canonical upstream
carriers from `CslibFrontier` (`Cslib.Algorithms.Lean.TSP.walkCost`,
`Cslib.Algorithms.Lean.TSP.heldKarp`) and `TauCeti` (`TauCeti.pauli`, `TauCeti.pauliCoord`):

- **Positively proved analytical results**: All classical TSP combinatorics and discrete
  Brachistochrone equivalences (Sections 2.1–2.2, `Eq. time`), all Bloch-sphere encoding and
  quantum optimal-time equivalences (Section 2.3 Steps I–III(a), `Eqs. eqn_psi, U, T, tau`, with
  the local typo repairs in [Formalization Notes](#formalization-notes)), the layer-`L₁`
  superposition expansion (`Eq. g1`), exact routing-chart operator counts, the Hermitian
  positive-semidefinite structure and `N = 3` invertibility / `N ≥ 4` spanning property of the
  Gram matrix `ℰ` (Section 2.3 Step III(b)), and all four concrete Appendix A cost-matrix optima
  (`B^{4S}`, `B^{5S}`, `B^{5A}`, `B^{8S}`).
- **Irreparably refuted analytical claims**: Two core analytical claims of the single-qubit
  superposition algorithm in Section 2.3 Step III(b) (`Eq. (12)` at `main.tex:258–264` on
  deviation-state meridians and `Eqs. EXK, MEQ` / `Eqs. (13)–(14)` at `main.tex:284–312` on
  deterministic Gram-system recovery and `|β_{j1}|²` ordering for `N ≥ 4`), together with the
  suboptimal tour reported in the `Fig. 5a` caption on `B^{8S}`, are formally disproved under
  standard Lean axioms in [Refuted Analytical Claims](#refuted-analytical-claims).
- **Not formalized**: Empirical numerical simulations in Section 3 (SPSA optimization histograms,
  noisy rotation error plots, and optimization landscape plots) lie outside deductive proof, and
  downstream procedural claims strictly dependent on the refuted `Eq. (12)` and `Eqs. EXK, MEQ`
  (single-unitary layer-`L₂` meridian decomposition of `|g_2⟩` and deterministic `|β_{j1}|²`-ordered
  tour extraction for `N ≥ 4`) are omitted apart from the formal counterexamples.

### Modules

- `Papers/arxiv_2407_17207/Defs.lean`: Core definitions for symmetric/asymmetric TSP cost matrices,
  Hamiltonian cycles (`tourCity`, `tourCost`, `tspOptCost`), discrete Brachistochrone geometry
  (`brachistochroneAngle`, `brachistochroneSegment`, `brachistochroneTourTime`,
  `brachistochroneOptTime`), Bloch-sphere states and vectors (`blochState`, `paperBlochState`,
  `blochVector`, `cityState`), Pauli axis-angle rotation operators (`pauliRotOp`), quantum optimal
  time functional (`blochOptimalTime`, `blochTourTime`, `blochOptTime`), routing-chart operator
  index sets (`UpOperatorIndex`, `RoutingOpIndex`), penultimate-layer Gram system
  (`penultimateGramMatrix`, `penultimateOverlapVec`), and Appendix cost matrices (`costMatrix4S`,
  `costMatrix5S`, `costMatrix5A`, `costMatrix8S`).
- `Papers/arxiv_2407_17207/Brachistochrone.lean`:
  - `card_tsp_tours`, `length_tsp_permutations`: exact `(N - 1)!` route count (`main.tex:96`).
  - `tourCost_eq_sum`, `isLeast_tourCost_tspOptCost`: exact bridge between `tourCost`, cyclic
    edge sums, and `Cslib.Algorithms.Lean.TSP.heldKarp` (`main.tex:98–103`, Eq. `mainobj`).
  - `tourCost_revTour`, `revTour_ne_self`: two-fold reversal degeneracy for symmetric TSP with
    `N ≥ 3` cities (`main.tex:365`).
  - `brachistochroneSegment_dist`, `div_cos_brachistochroneAngle`,
    `brachistochroneTourTime_eq_div`, `brachistochroneOptTime_eq_div`,
    `isMin_brachistochroneTourTime_iff`: exact equivalence `Q = D / v` between classical TSP and
    the finite discrete Brachistochrone problem (`main.tex:129–140`, Eq. `time`).
- `Papers/arxiv_2407_17207/BlochEncoding.lean`:
  - `norm_blochState`, `blochVector_blochState`, `paperBlochState_blochVector_ne`,
    `blochGeodesicDist_cityState`, `inner_cityState_self_eq_cos_half`: unit-norm Bloch states,
    exact spherical coordinates (with counterexample for literal Eq. `eqn_psi`), exact meridian
    geodesic distance `B i j`, and exact overlap `⟨P_{ij}|P_{ii}⟩ = cos(B i j / 2)`.
  - `pauliRotOp_mem_unitaryGroup`, `det_pauliRotOp`, `blochVector_pauliRotOp_mulVec`,
    `pauliRotOp_up_cityState`, `pauliRotOp_half_angle_ne`: `pauliRotOp` lies in `SU(2)`, acts on
    Bloch vectors by Rodrigues' rotation formula, and maps `|P_{ii}⟩` to `|P_{ij}⟩` exactly
    (with counterexample for the half-angle literal Eq. `U`).
  - `blochOptimalTime_self`, `blochOptimalTime_orthonormal`, `blochOptimalTime_cityState`,
    `blochTourTime_eq_div`, `blochOptTime_eq_div`, `isMin_blochTourTime_iff`,
    `blochTourTime_eq_brachistochrone_mul`: exact universal one-to-one correspondence
    `T = D / (2 |ω|) = (v / (2 |ω|)) Q` across all `N ≥ 2` and `0 ≤ B i j ≤ π/2`
    (`main.tex:200–211`, Eqs. `T`, `tau`).
- `Papers/arxiv_2407_17207/SuperpositionAndGram.lean`:
  - `layer1_superposition_eq`: exact layer-`L₁` superposition expansion (`main.tex:228–241`,
    Eq. `g1`).
  - `card_upOperatorIndex`, `card_routingOpIndex`, `routingOp_paper_counts`: exact routing-chart
    operator counts `(N - 1)(2 + (N - 2)²)` and `2(N - 1)(2 + (N - 2)²)` (`36` for `N = 4`, `88`
    total / `44` up for `N = 5`, `408` up for `N = 9`; `main.tex:275, 367, 416`).
  - `penultimateGramMatrix_isHermitian`, `penultimateGramMatrix_posSemidef`,
    `penultimateGramMatrix_diag`, `eq_of_penultimateGramMatrix_mulVec`,
    `gram_invertible_three_cities`, `cityState_northPole_of_pi_div_two`,
    `gram_degenerate_at_north_pole`, `overcomplete_span_ge_four`: Hermitian positive-semidefinite
    structure, `N = 3` basis invertibility (with sharpness at `π/2`), and `N ≥ 4` spanning
    property of `ℰ X = K` (`main.tex:284–309`, `Eqs. EXK, MEQ`).
  - `down_rotation_maps_P12_to_P22`, `down_rotation_P1j_blochVector`,
    `down_rotation_off_meridian`, `penultimateGramMatrix_rank_le_two`,
    `det_penultimateGramMatrix_eq_zero`, `gram_system_nonunique_ge_four`,
    `gram_ordering_not_determined`: formal refutations of `Eq. (12)` (`main.tex:257–265`) and
    `Eqs. EXK, MEQ` (`main.tex:284–312`).
- `Papers/arxiv_2407_17207/Examples.lean`:
  - `tspOptCost_costMatrix4S` (`1.83`), `tspOptCost_costMatrix5S` (`1.68`),
    `tspOptCost_costMatrix5A` (`1.22`), `tspOptCost_costMatrix8S` (`2.37`), together with
    explicit optimal tour witnesses (`optTour4S_attains`, `optTour5S_attains`,
    `optTour5A_attains`, `optTour8S_attains`), `fig5a_caption_tour_suboptimal` (`main.tex:389`),
    and unconditional non-degenerate joint-hypothesis non-vacuity witnesses
    (`nonvacuity_brachistochrone_and_bloch`, `nonvacuity_gram_nondeterminism_4city`).

## Refuted Analytical Claims

The following analytical claims in `arXiv:2407.17207v1` (`main.tex`) are formally refuted under
standard Lean axioms (retaining all standing and implicit encoding hypotheses):

- **Penultimate-layer Gram system `ℰ X = K` and dominant-cycle determination (`Eqs. EXK, MEQ`,
  `Eqs. (13)–(14)`, `main.tex:284-312`, `arXiv:2407.17207v1`)**: formally refuted by
  `Papers.arxiv_2407_17207.penultimateGramMatrix_rank_le_two`,
  `Papers.arxiv_2407_17207.det_penultimateGramMatrix_eq_zero`,
  `Papers.arxiv_2407_17207.gram_system_nonunique_ge_four`, and
  `Papers.arxiv_2407_17207.gram_ordering_not_determined` (with unconditional 4-city non-vacuity
  witness `Papers.arxiv_2407_17207.nonvacuity_gram_nondeterminism_4city`). The paper treats
  singularity of the `(N - 1) × (N - 1)` Gram matrix `ℰ` as occurring only in special cases (such
  as coinciding states), claims finding `X` from `ℰ X = K` stays deterministic, and determines
  the dominant Hamiltonian cycle by sorting `|β_{j1}|²` in descending order. Because all
  single-qubit states lie in 2-dimensional `ℂ²`, `rank(ℰ) ≤ 2` and `det(ℰ) = 0` hold
  unconditionally for every `N ≥ 4` (even when all states lie on distinct meridians); `ℰ X = K`
  never has a unique solution; and for every generic penultimate state `g` and every pair of
  distinct cities `j ≠ k`, `ℰ X = K` admits exact state-decomposing solutions with both
  `‖X k‖² < ‖X j‖²` and `‖X' j‖² < ‖X' k‖²`. (For `N = 3`,
  `Papers.arxiv_2407_17207.gram_invertible_three_cities` confirms `ℰ` is invertible and `ℰ X = K`
  has a unique solution.)
  - Downstream results not formalized (depend on refuted `Eqs. EXK, MEQ`): deterministic
    recovery of `X` from `ℰ X = K` for `N ≥ 4`, unique extraction of the dominant Hamiltonian cycle
    and its cost `D` by sorting `|β_{j1}|²` (`main.tex:273, 309-313`), and the illustrative 4-city
    post-processing example (`main.tex:315-317`).
- **Deviation states `|P_{22}^j⟩` on the `P_{22} - P_0` meridian (`Eq. (12)`, `main.tex:257-265`,
  `arXiv:2407.17207v1`)**: formally refuted by
  `Papers.arxiv_2407_17207.down_rotation_off_meridian` (together with
  `Papers.arxiv_2407_17207.down_rotation_maps_P12_to_P22` and
  `Papers.arxiv_2407_17207.down_rotation_P1j_blochVector`). While the geodesic down-rotation
  `U^d_{12-22}` sends `|P_{12}⟩` to `|P_{22}⟩`, whenever `0 < B 0 1 < π/2`, `0 ≤ B 0 j ≤ π/2`,
  and `B 0 j ≠ B 0 1`, the rotated Bloch vector of `U^d_{12-22}|P_{1j}⟩` has nonzero
  `x`-coordinate `-sin(B 0 j - B 0 1) sin(B 0 1) ≠ 0` and never lies on the `P_{22} - P_0`
  meridian (`x = 0`).
  - Downstream results not formalized (depend on refuted `Eq. (12)`): the meridian-coordinate
    formula for `|P_{22}^j⟩` (`main.tex:258-265`) and the layer-`L₂` meridian decomposition of
    `|g_2⟩` via a single shared down-rotation per destination city (`main.tex:266`).
- **Optimal tour claimed for `B^{8S}` (`Fig. 5a caption`, `main.tex:389`, `arXiv:2407.17207v1`)**:
  formally refuted by `Papers.arxiv_2407_17207.fig5a_caption_tour_suboptimal` (together with
  `Papers.arxiv_2407_17207.tspOptCost_costMatrix8S` and
  `Papers.arxiv_2407_17207.optTour8S_attains`). On the Appendix matrix `B^{8S}` (`Eq. cm8`,
  `main.tex:485-496`), the exact optimal tour cost is `2.37` (attained by
  `1 → 5 → 6 → 3 → 8 → 2 → 4 → 7 → 1` and its reversal), whereas the route
  `c_2 → c_8 → c_6 → c_4 → c_3 → c_7 → c_5 → c_1 → c_2` stated in `main.tex:389` has cost
  `3.56 > 2.37`.
  - Downstream results not formalized (depend on refuted `Fig. 5a caption`): optimality of the
    `Fig. 5a` caption route on `B^{8S}` (`main.tex:389`).

## Formalization Notes

All statements below were verified directly against the compiled TeX of `arXiv:2407.17207v1`
(`main.tex`) under standard Lean axioms:

1. **Bloch-state azimuthal phase factor (`main.tex:161`, Eq. `eqn_psi`, local repair)**: The
   compiled equation writes `|P_{kl}⟩ = cos(ξ_{kl}/2)|0⟩ + e^{i φ_{kl}/2} sin(ξ_{kl}/2)|1⟩` with
   half-azimuth `φ_{kl}/2` instead of the standard Bloch phase `e^{i φ_{kl}}`. In
   `BlochEncoding.lean`, `paperBlochState_blochVector_ne` proves that the literal half-azimuth
   formula fails to recover the Cartesian Bloch vector `(sin ξ cos φ, sin ξ sin φ, cos ξ)` at
   `(ξ, φ) = (π/2, π)` (yielding `(0, 1, 0)` instead of `(-1, 0, 0)`). Using the standard phase
   `e^{i φ}` (`blochState`), `blochVector_blochState` recovers exact spherical coordinates while
   preserving all same-meridian inner products (`inner_blochState_same_azimuth`).
2. **Bloch-sphere rotation angle (`main.tex:180`, Eq. `U`, local repair)**: The compiled text
   defines the rotation angle in `U(δ, n) = cos(δ/2) I - i sin(δ/2)(n · σ)` as
   `δ = arccos ⟨P_{ij}|P_{kl}⟩`. Along a meridian this evaluates to `s_{ij}/2`, whereas
   `SU(2) → SO(3)` rotates the Bloch vector by angle `δ`, so transporting `|P_{ii}⟩` to
   `|P_{ij}⟩` requires the geodesic angle `δ = 2 arccos ⟨P_{ij}|P_{ii}⟩ = s_{ij}`. In
   `BlochEncoding.lean`, `pauliRotOp_half_angle_ne` proves that the literal half-angle rotates
   `|P_{ii}⟩` only halfway along the meridian whenever `0 < s_{ij} ≤ π/2`, while
   `pauliRotOp_up_cityState` proves exact transport with `δ = s_{ij}`.
3. **Polar non-degeneracy bound `0 ≤ B_{j1} < π/2` (`main.tex:168, 309`, domain tightening)**: In
   `SuperpositionAndGram.lean`, the theorems `pairwise_linearIndependent_cityState`,
   `span_pair_cityState_eq_top`, `gram_invertible_three_cities`, `overcomplete_span_ge_four`, and
   `gram_ordering_not_determined` sharpen the encoding bound `0 ≤ s_{ij} ≤ π/2` (`main.tex:168`)
   to `0 ≤ B_{j1} < π/2` for `j ≠ 0`. Conversely, `cityState_northPole_of_pi_div_two` and
   `gram_degenerate_at_north_pole` prove that this strict upper bound is sharp: at the endpoint
   `s_{j1} = π/2`, `|P_{j1}⟩` collapses to the north pole `P_0 = |0⟩`, so two cities with
   `B_{j1} = B_{k1} = π/2` yield identical states and a singular Gram matrix (`det(ℰ) = 0`) even
   for `N = 3`. The universal singularity theorems (`penultimateGramMatrix_rank_le_two`,
   `det_penultimateGramMatrix_eq_zero`, `gram_system_nonunique_ge_four`) require no bound on `B`.
4. **Irreparably refuted claims cross-reference (`main.tex:257-265, 284-312, 389`)**: See
   [Refuted Analytical Claims](#refuted-analytical-claims) above for the formal disproofs of
   `Eq. (12)` (`main.tex:257-265`, `Papers.arxiv_2407_17207.down_rotation_off_meridian`),
   `Eqs. EXK, MEQ` (`main.tex:284-312`, `Papers.arxiv_2407_17207.penultimateGramMatrix_rank_le_two`,
   `Papers.arxiv_2407_17207.det_penultimateGramMatrix_eq_zero`,
   `Papers.arxiv_2407_17207.gram_system_nonunique_ge_four`,
   `Papers.arxiv_2407_17207.gram_ordering_not_determined`), and the `Fig. 5a` caption route
   (`main.tex:389`, `Papers.arxiv_2407_17207.fig5a_caption_tour_suboptimal`).
