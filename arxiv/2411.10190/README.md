# Interpolating Quasiregular Power Mappings (`arXiv:2411.10190`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Interpolating quasiregular power mappings** by Jack Burkart, Alastair N. Fletcher, and Daniel A. Nicks (`arXiv:2411.10190`, 2024, updated `2025-03-19`; *Transactions of the American Mathematical Society*, 2025, DOI `https://doi.org/10.1090/tran/9529`).

## Source & Attribution

- **Title**: *Interpolating quasiregular power mappings*
- **Author(s)**: Jack Burkart, Alastair N. Fletcher, Daniel A. Nicks
- **Copyright**: Copyright © 2024–2025 Jack Burkart, Alastair N. Fletcher, Daniel A. Nicks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10190 (`arXiv:2411.10190v2`, 2024; updated `2025-03-19`); DOI: https://doi.org/10.1090/tran/9529; *Transactions of the American Mathematical Society* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, corollary, theorem, and mathematical remark in Sections 1–5 of the paper is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, megatheorems, or unproved hypotheses.

All paper-specific declarations reside inside `namespace Papers.arxiv_2411_10190` and are stated on shared mathematical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- Euclidean spaces `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)` (`Mathlib`), weak Fréchet derivatives `TauCeti.HasWeakFDerivOn`, and filled hulls `TauCeti.filledHull` (`TauCeti`);
- Analytic quasiregular maps `MeasureTheory.IsQuasiregularOn`, `MeasureTheory.IsKQuasiregularOn`, `MeasureTheory.IsQuasiregular`, and dilatation functionals `MeasureTheory.maxDilatationOn` (`PaperLib/Analysis/Quasiregular/Basic.lean`), together with geometric quasiconformal maps `MeasureTheory.IsQuasiconformalMapOn` (`PaperLib/Analysis/Quasiconformal/QuasiconformalMap.lean`);
- Conformal capacity zero `MeasureTheory.IsConformalCapacityZero`, the blowing-up Julia set `Dynamics.blowupJuliaSet`, the quasi-Fatou set `Dynamics.quasiFatouSet`, and topological component predicates `Dynamics.IsQuasiFatouComponent`, `Dynamics.IsHollow`, `Dynamics.IsFull`, `Dynamics.IsBoundaryComponent`, and `Dynamics.IsWanderingComponent` (`PaperLib/Analysis/Quasiregular/Dynamics.lean`);
- Spatial Zorich maps `MeasureTheory.zorichMap`, the reflection group `MeasureTheory.zorichGroup`, uniformly quasiregular Schröder power maps `MeasureTheory.zorichPowerMap`, and Rickman's explicit sinusoidal base map `MeasureTheory.stdZorichBaseMap` (`PaperLib/Analysis/Quasiregular/{Zorich,ZorichRegularity,ZorichPower}.lean`).

## Section-to-Module Mapping

| Paper section & results | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Section 2.1: quasiregular maps, conformal capacity zero, $J(f)$, $QF(f)$, hollow/full domains | `PaperLib/Analysis/Quasiregular/Basic.lean`, `PaperLib/Analysis/Quasiregular/Dynamics.lean` | `MeasureTheory.IsQuasiregularOn`, `MeasureTheory.IsKQuasiregularOn`, `MeasureTheory.IsQuasiregular`, `MeasureTheory.maxDilatationOn`, `MeasureTheory.IsConformalCapacityZero`, `Dynamics.blowupJuliaSet`, `Dynamics.quasiFatouSet`, `Dynamics.IsHollow`, `Dynamics.IsBoundaryComponent` |
| Sections 2.2–2.3, eqs. (1)–(4): Zorich maps $\mathcal{Z}$ and power maps $p_d$ | `PaperLib/Analysis/Quasiregular/Zorich.lean`, `PaperLib/Analysis/Quasiregular/ZorichRegularity.lean`, `PaperLib/Analysis/Quasiregular/ZorichPower.lean` | `MeasureTheory.ZorichBaseMap`, `MeasureTheory.zorichGroup`, `MeasureTheory.zorichMap`, `MeasureTheory.isQuasiregularOn_zorichMap`, `MeasureTheory.zorichPowerMap`, `MeasureTheory.isQuasiregularOn_zorichPowerMap`, `MeasureTheory.stdZorichBaseMap` |
| Section 3, Lemma 3: piecewise-linear prism map $\alpha' : U \to V$ | `Papers/arxiv_2411_10190/PiecewiseLinear.lean` | `alphaPrime`, `alphaPrimeInv`, `alphaPrimeHomeomorph`, `alphaPrime_base`, `alphaPrime_top`, `alphaPrime_flapsF0`, `alphaPrime_upperFacesU`, `isQuasiregularOn_alphaPrime` |
| Section 3, eq. (5) & Lemma 4: reflection extension $\alpha$ off the flap grid $F$ | `Papers/arxiv_2411_10190/SlabExtension.lean` | `flapsGridF`, `slabDomain`, `alphaBeam`, `alphaSlab`, `alphaSlab_reflect_odd`, `alphaSlab_top`, `alphaSlab_base`, `alphaSlab_zorichGroup`, `alphaSlab_flap_limits_single`, `alphaSlab_flap_limits_corner`, `isQuasiregularOn_alphaSlab` |
| Section 3, Lemma 5, eqs. (7)–(9): $9$-quasiconformal closing map $\beta = \mu \circ \nu \circ \mu$ | `Papers/arxiv_2411_10190/ClosingWinding.lean`, `Papers/arxiv_2411_10190/ClosingMap.lean` | `closingMu`, `closingNu`, `closingSupportX`, `closingBeta`, `closingBeta_reflect_z`, `closingBeta_eq_id_of_notMem_X`, `isQuasiconformalMapOn_closingBeta`, `isQuasiregularOn_closingBeta`, `closingBeta_image_sphere_eq_disc`, `closingBeta_surj_ball_sdiff_disc` |
| Sections 3 & 4.1, eq. (6), Theorem 2, Lemma 6, Theorem 7, eq. (10): round-ring interpolations $P$ and $F_{R,d,c}$ | `Papers/arxiv_2411_10190/Interpolation.lean` | `roundRing`, `nonnegZAxis`, `interpMapG`, `interpMapP`, `isQuasiregularOn_interpMapP`, `interpMapP_inner`, `interpMapP_outer`, `interpMapP_surjOn`, `interpMapP_homeomorph_zaxis`, `thm_interp`, `interpMapGen`, `isQuasiregularOn_interpMapGen`, `thm_interp_gen` |
| Sections 4 & 5, eqs. (12)–(13), Lemma 9, Lemma 19: radius/coefficient bounds, $\Gamma_{k,n}$ radii, fast/slow growth parameters | `Papers/arxiv_2411_10190/Parameters.lean` | `hollowDeg`, `hollowCoeff`, `hollowRadius`, `hollowRadius_succ_ge`, `gammaInner`, `gammaOuter`, `gammaRadius`, `tendsto_gammaRadius`, `growthR`, `growthS`, `growthC`, `exists_fast_growth_params`, `exists_slow_growth_params` |
| Section 4, eq. (14), Lemma 8, Lemmas 10–14, Proposition 15, Lemma 16, Corollary 17, Lemma 18, Theorem 1: bounded hollow quasi-Fatou components and spherical Julia components | `Papers/arxiv_2411_10190/HollowComponents.lean` | `hollowMap`, `isQuasiregularOn_hollowMap`, `hollowMap_homeomorph_zaxis`, `hollowMap_akcovering`, `hollowMap_bk`, `hollowMap_vk_covering`, `hollowGammaN_eq_roundRing`, `hollowGamma_eq_sphere`, `hollowMap_blowup`, `hollowGamma_subset_blowupJuliaSet`, `hollowRingB_subset_quasiFatouSet`, `hollowGamma_connectedComponentIn_blowupJuliaSet`, `disjoint_quasiFatouComponent_hollowRingB`, `hollowOmega`, `zaxis_mem_gamma_or_quasiFatouSet`, `thm_hollow` |
| Section 5, Lemma 19, eq. (23), Theorem 20 (eqs. (24)–(25)), and $\lambda_n \equiv 1$ remark: quasiregular maps with arbitrarily fast or arbitrarily slow growth | `Papers/arxiv_2411_10190/GrowthRates.lean` | `growthMap`, `isQuasiregularOn_growthMap`, `maxModulus`, `maxModulus_growthMap_R`, `maxModulus_growthMap_S`, `thm_fast_growth`, `exists_quasiregular_fast_growth`, `thm_slow_growth`, `exists_quasiregular_slow_growth`, `isQuasiregularOn_growthMap_const_one` |

## Formalization Notes

All 20 numbered statements of the paper (Theorems 1, 2, 7, and 20; Proposition 15; Corollary 17; and Lemmas 3–6, 8–14, 16, 18, and 19), together with the closing remarks in Sections 4 and 5, are formalized faithfully without substantive divergences. Two minor enhancements are included for convenience:

- **Corollary 17 (`hollowGamma_connectedComponentIn_blowupJuliaSet`)**: proved for all $k \ge 1$, slightly generalizing the paper's stated hypothesis $k \ge 2$, since the boundary spheres of $\Gamma_{1,n}$ already map into $B_{1+n}$ and $B_{2+n}$ inside $QF(f)$.
- **Theorem 1 (`thm_hollow`, `thm_hollow_nat`)**: stated in both the paper's $1$-indexed form (`k ≥ 1`) and a $0$-indexed Lean variant (`thm_hollow_nat`).
