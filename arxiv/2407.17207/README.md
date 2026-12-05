# Solving The Travelling Salesman Problem Using A Single Qubit (`arXiv:2407.17207`)

Lean 4 (`v4.36.0`) formalization of the mathematical framework, exact encoding equivalences,
combinatorial counts, concrete Appendix TSP instances, and formalization notes for *Solving The
Travelling Salesman Problem Using A Single Qubit* (`arXiv:2407.17207`).

## Source & Attribution

- **Title**: *Solving The Travelling Salesman Problem Using A Single Qubit*
- **Author(s)**: Kapil Goswami, Gagan Anekonda Veereshi, Peter Schmelcher, Rick Mukherjee
- **Copyright**: Copyright © 2024 Kapil Goswami, Gagan Anekonda Veereshi, Peter Schmelcher, Rick Mukherjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17207 (`arXiv:2407.17207`); DOI: https://doi.org/10.1088/2058-9565/ae1e9a
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All mathematical definitions and theorems in `Papers.arxiv_2407_17207` are proved under standard
Lean axioms, reusing canonical upstream carriers from `CslibFrontier`
(`Cslib.Algorithms.Lean.TSP.walkCost`, `Cslib.Algorithms.Lean.TSP.heldKarp`) and `TauCeti`
(`TauCeti.pauli`, `TauCeti.pauliCoord`). Empirical numerical simulations (SPSA optimization
histograms, noisy rotation error plots, and optimization landscape plots in Section 3) are
outside the scope of deductive proof; all analytical claims in Sections 2 and the Appendix are
formalized.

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
  - `norm_blochState`, `blochVector_blochState`, `blochGeodesicDist_cityState`,
    `inner_cityState_self_eq_cos_half`: unit-norm Bloch states, exact spherical coordinates, exact
    meridian geodesic distance `B i j`, and exact overlap `⟨P_{ij}|P_{ii}⟩ = cos(B i j / 2)`.
  - `pauliRotOp_mem_unitaryGroup`, `det_pauliRotOp`, `blochVector_pauliRotOp_mulVec`,
    `pauliRotOp_up_cityState`: `pauliRotOp` lies in `SU(2)`, acts on Bloch vectors by Rodrigues'
    rotation formula, and maps `|P_{ii}⟩` to `|P_{ij}⟩` exactly.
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
    `gram_invertible_three_cities`, `overcomplete_span_ge_four`: Hermitian positive-semidefinite
    structure, `N = 3` basis invertibility, and `N ≥ 4` spanning property of `ℰ X = K`
    (`main.tex:284–309`, Eqs. `EXK`, `MEQ`).
- `Papers/arxiv_2407_17207/Examples.lean`:
  - `tspOptCost_costMatrix4S` (`1.83`), `tspOptCost_costMatrix5S` (`1.68`),
    `tspOptCost_costMatrix5A` (`1.22`), `tspOptCost_costMatrix8S` (`2.37`), together with
    explicit optimal tour witnesses (`optTour4S_attains`, `optTour5S_attains`,
    `optTour5A_attains`, `optTour8S_attains`) and unconditional non-degenerate joint-hypothesis
    non-vacuity witnesses (`nonvacuity_brachistochrone_and_bloch`,
    `nonvacuity_gram_nondeterminism_4city`).

## Formalization Notes

All statements below were verified directly against the compiled TeX of `arXiv:2407.17207`
(`main.tex`) under standard Lean axioms:

1. **Bloch-state azimuthal phase factor (`main.tex:161`, Eq. `eqn_psi`)**: The compiled equation
   writes `|P_{kl}⟩ = cos(ξ_{kl}/2)|0⟩ + e^{i φ_{kl}/2} sin(ξ_{kl}/2)|1⟩` with half-azimuth
   `φ_{kl}/2` instead of the standard Bloch phase `e^{i φ_{kl}}`. In `BlochEncoding.lean`,
   `paperBlochState_blochVector_ne` proves that the literal half-azimuth formula fails to recover
   the Cartesian Bloch vector `(sin ξ cos φ, sin ξ sin φ, cos ξ)` at `(ξ, φ) = (π/2, π)`
   (yielding `(0, 1, 0)` instead of `(-1, 0, 0)`). Using the standard phase `e^{i φ}`
   (`blochState`), `blochVector_blochState` recovers exact spherical coordinates while preserving
   all same-meridian inner products (`inner_blochState_same_azimuth`).
2. **Bloch-sphere rotation angle (`main.tex:180`, Eq. `U`)**: The compiled text defines the
   rotation angle in `U(δ, n) = cos(δ/2) I - i sin(δ/2)(n · σ)` as `δ = arccos ⟨P_{ij}|P_{kl}⟩`.
   Along a meridian this evaluates to `s_{ij}/2`, whereas `SU(2) → SO(3)` rotates the Bloch
   vector by angle `δ`, so transporting `|P_{ii}⟩` to `|P_{ij}⟩` requires the geodesic angle
   `δ = 2 arccos ⟨P_{ij}|P_{ii}⟩ = s_{ij}`. In `BlochEncoding.lean`, `pauliRotOp_half_angle_ne`
   proves that the literal half-angle rotates `|P_{ii}⟩` only halfway along the meridian whenever
   `0 < s_{ij} ≤ π/2`, while `pauliRotOp_up_cityState` proves exact transport with `δ = s_{ij}`.
3. **Deviation states `|P_{22}^j⟩` off the target meridian (`main.tex:257–265`, Eq. (12))**: The
   compiled text states that applying the down-rotation `U^d_{12-22}` to `|P_{1j}⟩` (`j ≠ 2`)
   produces a state `|P_{22}^j⟩` lying on the meridian connecting `P_{22}` to the pole `P_0`.
   In `SuperpositionAndGram.lean`, `down_rotation_maps_P12_to_P22` verifies that `U^d_{12-22}`
   maps `|P_{12}⟩` to `|P_{22}⟩`, while `down_rotation_off_meridian` proves that for the 4-city
   equidistant encoding with `0 < s_{12} < π/2` and `s_{1j} ≠ s_{12}`, the Bloch vector of
   `U^d_{12-22}|P_{1j}⟩` has nonzero `x`-coordinate `-sin(s_{1j} - s_{12}) sin(s_{12}) ≠ 0`, so
   it does not lie on the `P_{22} - P_0` meridian (`x = 0`).
4. **Universal singularity and non-uniqueness of the Gram system `ℰ X = K` for `N ≥ 4`
   (`main.tex:309–312`, Eqs. `EXK`, `MEQ`)**: The compiled text treats singularity of the
   `(N - 1) × (N - 1)` Gram matrix `ℰ_{jk} = ⟨P_{j1}|P_{k1}⟩` as occurring only in special cases
   (such as coinciding states) and determines the dominant Hamiltonian cycle by sorting
   `|β_{j1}|²` from `ℰ X = K`. Because all states live in the 2-dimensional single-qubit space
   `ℂ²`, `penultimateGramMatrix_rank_le_two` proves `rank(ℰ) ≤ 2` universally,
   `det_penultimateGramMatrix_eq_zero` proves `det(ℰ) = 0` for every `N ≥ 4` (even when all
   states lie on distinct meridians), `gram_system_nonunique_ge_four` proves non-uniqueness of
   every consistent solution, and `gram_ordering_not_determined` proves that for any generic
   penultimate state `g` and any two distinct cities `j ≠ k`, `ℰ X = K` admits exact solutions
   with `|X_k|² < |X_j|²` as well as exact solutions with `|X_j|² < |X_k|²`. By contrast, for
   `N = 3`, `gram_invertible_three_cities` confirms that `ℰ` is invertible and `ℰ X = K` has a
   unique solution.
5. **Fig. 5a caption tour on `B^{8S}` (`main.tex:389`, Appendix Eq. `cm8`)**: In `Examples.lean`,
   `tspOptCost_costMatrix8S` and `optTour8S_attains` prove that the exact optimal tour cost of the
   printed 8-city matrix `B^{8S}` is `2.37` (attained by `1 → 5 → 6 → 3 → 8 → 2 → 4 → 7 → 1` and
   its reversal), whereas `fig5a_caption_tour_suboptimal` proves that the route
   `c_2 → c_8 → c_6 → c_4 → c_3 → c_7 → c_5 → c_1 → c_2` stated in the caption of Fig. 5a has
   cost `3.56 > 2.37`.
