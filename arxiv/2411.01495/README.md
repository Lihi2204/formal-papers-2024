# Interval Maps Mimicking Circle Rotations (`arXiv:2411.01495`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, and Georgios Piliouras, *Interval maps mimicking circle rotations* (`arXiv:2411.01495v1`).

## Mathematical Scope

All definitions, lemmas, propositions, theorems, and corollaries in this formalization are proved completely with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Defs.lean`)**: Formalizes the family $\mathfrak{F}$ (`IsRotationMimickingMap`) of smooth maps $F(x) = x + b - g(x)$ ($b = k/n$ with $0 < k < n$ coprime) having negative Schwarzian derivative and satisfying assumptions (A), (B), and (C), the piecewise-linear comparison rotation $G$ (`idealPiecewiseRotation`), global finite-time attraction into the invariant interval $[b - 1, b]$ (`mapsTo_Icc_of_ab`, `orbit_enters_Icc_of_ab`, `mapsTo_Icc`, `orbit_enters_Icc`), Remark 2.1 odd-half symmetry equivalences (`symmetric_reflection_properties`), Remark 2.2 and Eq. (6) separation bounds $|G^i(x) - x| \ge 1/n$ and $n$-periodicity on $[b - 1, b)$ (`idealPiecewiseRotation_iterate_period_n`, `idealPiecewiseRotation_Icc_properties`), and spatial reflection conjugacy (`IsRotationMimickingMap.reflection`).
- **Section 3 (`BasicIntervals.lean`, `PeriodicOrbit.lean`, `BasinAttraction.lean`, `RotationOrder.lean`)**:
  - **Lemma 3.1**: Existence of a unique attracting periodic orbit of minimal period $n$ in $(b - 1, b)$ lying in the first and third laps ($x < y_-$ and $x > y_+$), with both critical points $y_-, y_+$ in its immediate basin (`lemma_3_1_attracting_periodic_orbit`, `critical_pts_mem_immediate_basin`, `critical_pts_mem_immediate_orbit_basin`).
  - **Lemma 3.2**: Full Lebesgue measure of the basin of attraction in $\mathbb{R}$ (`lemma_3_2_attracting_periodic_orbit_ae`, `lemma_3_2_full_trajectory_ae`, `subseqBasin_eq_orbitBasin`), proved via cross-ratio expansion, macroscopic Koebe distortion, hyperbolicity of non-postcritical periodic points, and the Lebesgue density theorem.
  - **Theorem 3.3**: Combined existence, full Lebesgue-measure attraction, lap location, and linear/cyclic order equivalence with circle rotation by $b = k/n$ on $\mathrm{AddCircle}\,(1 : \mathbb{R})$ (`periodic_orbit_rotation_order`, `theorem_3_3_rotation_mimicking_orbit`, `theorem_3_3_rotation_mimicking_orbit_full`), together with unconditional non-vacuity (`exists_rotationMimickingMap_witness`).
- **Section 4 (`EosMaps.lean`, `RemarkKernels.lean`, `RotationOrder.lean`)**: Formalizes the EOS family $F(x) = x + b - (e^{-ax} + 1)^{-1}$, linear rescaling conjugacy with the two-predator-one-prey map $f_{PP}$ (`predatorPreyMap_semiconj`), logit conjugacy with the multiplicative weights update map $f_{MW}$ on $[0, 1]$ and $(0, 1)$ (`mwuMap_mapsTo_Icc`, `logitCoord_mwuMap`, `mwuMap_eosKernel`), difference bounds Eqs. (9)–(10), negative Schwarzian derivative for $a > 4$ (`hasNegSchwarzianOn_eosMap`), critical-point characterization and bounds Eqs. (11) and (12) (`deriv_eosMap_eq_zero_iff`, `eosCritPlus_bounds`, `eosMap_critPlus_bounds`), membership of EOS maps in $\mathfrak{F}$ for all sufficiently large $a$ (`exists_eosMap_isRotationMimickingMap`, `exists_eosMap_attracting_periodic_orbit`), and both Remark 4.1 families—the arctangent kernel (`exists_arctanKernel_isRotationMimickingMap`, `exists_arctanKernel_attracting_periodic_orbit`) and the Gaussian / error-function kernel (`exists_erfKernel_isRotationMimickingMap`, `exists_erfKernel_attracting_periodic_orbit`).
- **Section 5 (`EosMaps.lean`)**: As noted explicitly by the authors (Section 5), the numerical bifurcation observations for $b = k/11$ are heuristic explanations rather than rigorous proofs; the exact algebraic reflection identities (`eosMap_neg_conj`, `eosMap_add_neg`), the piecewise-linearized comparison map $\widetilde{F}$ (`piecewiseLinearizedEosMap`, `piecewiseLinearizedEosMap_add_neg`, `abs_eosMap_sub_piecewiseLinearizedEosMap_le`), and the Farey neighbor determinant/coprimality identities (`farey_neighbor_det_and_coprime`) are formalized.

## Formalization Notes

- In Section 2 (`rotation-arXiv.tex`, line 223), the displayed formula for $SF$ omits the exponent $2$ on $(F''/F')$, writing $SF = F'''/F' - \frac{3}{2}(F''/F')$; this formalization uses the standard Schwarzian derivative $SF = F'''/F' - \frac{3}{2}(F''/F')^2$ (`Dynamics.schwarzian` / `Dynamics.HasNegSchwarzianOn`).
- In Section 2, Eq. (4) leaves $G(0)$ unspecified, and Remark 2.2 (which contains Eq. (6) for $|G^i(x) - x| \ge 1/n$) states $G^n(x) = x$ on $[b - 1, b]$ prior to gluing endpoints; setting $G(0) = b - 1$ (`idealPiecewiseRotation`) maps $[b - 1, b]$ into $[b - 1, b)$, so $G^n(x) = x$ holds on $[b - 1, b)$ and $G^n(b) = b - 1$ on $\mathbb{R}$, while $G^n(x) = x$ holds on all of $[b - 1, b]$ after gluing $b - 1$ with $b$ in $\mathrm{AddCircle}\,(1 : \mathbb{R})$ (`idealPiecewiseRotation_Icc_properties`).

## Module Structure

- `Papers/arxiv_2411_01495.lean`: Root module exporting all paper modules.
- `Papers/arxiv_2411_01495/Defs.lean`: Section 2 definitions (`intervalMap`, `idealPiecewiseRotation`, `IsRotationMimickingMap`), global attraction to $[b - 1, b]$, Remarks 2.1–2.2, and reflection conjugacy.
- `Papers/arxiv_2411_01495/BasicIntervals.lean`: Basic subintervals $[m/n, (m + 1)/n]$, integer cell itinerary `rotationCellIndex`, and forward orbit estimates for $u = y_+$.
- `Papers/arxiv_2411_01495/PeriodicOrbit.lean`: Lemma 3.1 (`lemma_3_1_attracting_periodic_orbit`) constructing the lap $[y_+, v]$ of $F^n$ and its attracting period-$n$ orbit.
- `Papers/arxiv_2411_01495/BasinAttraction.lean`: Immediate-basin membership (`critical_pts_mem_immediate_basin`, `critical_pts_mem_immediate_orbit_basin`, `subseqBasin_eq_orbitBasin`) and Lemma 3.2 (`lemma_3_2_attracting_periodic_orbit_ae`, `lemma_3_2_full_trajectory_ae`) proving full Lebesgue measure of the basin of attraction on $\mathbb{R}$.
- `Papers/arxiv_2411_01495/RotationOrder.lean`: Theorem 3.3 (`periodic_orbit_rotation_order`, `theorem_3_3_rotation_mimicking_orbit`, `theorem_3_3_rotation_mimicking_orbit_full`), non-vacuity witness (`exists_rotationMimickingMap_witness`), and applications to EOS, arctangent, and Gaussian (`erf`) maps.
- `Papers/arxiv_2411_01495/EosMaps.lean`: Section 4 EOS family, domain conjugacies ($f_{PP}$, $f_{MW}$), negative Schwarzian derivative, critical-point estimates, and Section 5 algebraic/Farey identities.
- `Papers/arxiv_2411_01495/RemarkKernels.lean`: Symmetric kernel criteria (`of_symmetric_kernel_bounds`) and Remark 4.1 alternative families (`arctanKernel`, `erfKernel`).
- Reusable interval-dynamics modules in `PaperLib/Dynamics/Interval/`:
  - `PaperLib/Dynamics/Interval/KoebeDistortion.lean`: Cross-ratio expansion, macroscopic Koebe bounded distortion, bidirectional Lebesgue measure distortion, and Singer's one-sided fixed-point derivative bound.
  - `PaperLib/Dynamics/Interval/NonpostcriticalHyperbolic.lean`: Countable-critical null pullback and hyperbolicity of non-postcritical periodic points.
  - `PaperLib/Dynamics/Interval/BasinDensity.lean`: Global interval trapping and topological density of open attracting basins containing all critical points.
  - `PaperLib/Dynamics/Interval/RepellerMeasureZero.lean`: Lebesgue nullity of critical-free interval repellers and basin complements.

## Source & Attribution

- **Title**: *Interval maps mimicking circle rotations*
- **Author(s)**: Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras
- **Copyright**: Copyright © 2024 Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01495v1 (`arXiv:2411.01495v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
