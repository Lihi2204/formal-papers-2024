# Grid Peeling of Parabolas (`arXiv:2402.15787v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Grid Peeling of Parabolas* by Günter Rote, Moritz Rüber, and Morteza Saghafian (`arXiv:2402.15787v1`).

## Formalization Notes

None.

All 19 compiled mathematical definitions, observations, lemmas, propositions, and theorems in
`grid-peeling.tex` and `asymptotic-triangle.tex` (`arXiv:2402.15787v1`) were formalized and
proved cleanly as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Grid Peeling of Parabolas*
- **Author(s)**: Günter Rote, Moritz Rüber, Morteza Saghafian
- **Copyright**: Copyright © 2024 Günter Rote, Moritz Rüber, and Morteza Saghafian
- **Source**: https://arxiv.org/abs/2402.15787 (`arXiv:2402.15787v1`); arXiv cs.CG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All 19 compiled mathematical definitions, observations, lemmas, propositions, and theorems in `grid-peeling.tex` and `asymptotic-triangle.tex` (`arXiv:2402.15787v1`), together with the alternative period identities in Appendix A and the rational-axis unimodular extension in Section 1. Uncompiled draft/auxiliary source files (`general-curves.tex`, `horizontal-period.tex`, `proof-of-asymptotic.tex`, `superpeeling.tex`) and numerical plot/experiment sections are outside the compiled theorem scope.

## Module Overview

- Root export: `Papers/arxiv_2402_15787.lean` (`Papers.arxiv_2402_15787`)
- Upstream geometric prerequisite: `PaperLib.Geometry.AffineDifferentialGeometry.CurveShortening` (planar affine curve-shortening flow `Affine.IsAffineCurveShorteningFlow`, determinant/graph PDE characterizations, unimodular affine equivariance, and translating parabola solutions)
- Paper modules (`Papers/arxiv_2402_15787/`):
  - `Defs.lean`: lattice peeling operators (`peelStep`, `peelIter`), upward-closedness and hull saturation, peeled curves (`peelCurve`, `peelCurveFine`), average vertical speeds (`lowerAvgSpeed`, `upperAvgSpeed`, `HasAverageSpeed`), parabolas (`parabola`, `parabolaACSF`), `gridPeelingConst` (`c_g`), and triangle sums (`triangleVecSum`, `primTriangleVecSum`).
  - `GridParabola.lean`: slope sets `S_t`, edge vectors `V_t`, horizontal period `H_t`, grid parabola `P_t` (`gridParabola`, `gridParabolaInt`), vertical strips and extended strips, convexity, symmetry, and reference parabola `Π_t` (`refParabola`, `refParabolaInt`).
  - `SymmetryAndPeriod.lean`: slope-`1` midpoint `Q` and parity of `H_t`, period shear invariance of `P_t` and `Π_t`, translation/reflection invariance and bounded-offset comparison of average speeds, horizontal grid period of rational parabolas, and `b ↦ b + 2a` invariance.
  - `PeriodAsymptotics.lean`: divisor/totient formulas for `H_t` (Appendix A), Möbius-inversion error bounds for `R^α(u)` (Appendix B) and `U_t^α`, `H_t ~ 2ζ(3)t^3 / π²`, and fundamental-interval deviation between `P_t` and `Π_t`.
  - `SlopeSegments.lean`: consecutive slopes in `S_t`, Farey neighbor unimodularity, supporting linear functionals, and extended-strip progression arithmetic.
  - `PredictedPeel.lean`: deterministic local state evolution (`segStep`, `segState`, `predLeft`, `predRight`), consecutive-slope endpoint matching, and the predicted epigraph `predEpigraph` with its extreme points.
  - `GridParabolaPeriod.lean`: identification `peelIter m (gridEpigraph (gridParabolaInt t)) = predEpigraph t m`, Observation 2, Lemma 5, Proposition 4, Theorem 2 (periodic vertical reproduction of `P_t`), and exact speed `1 / (2 ⌊t / 2⌋ + 1)`.
  - `ParabolaSpeedBounds.lean`: global `O(t² log t)` bound between `P_t` and `Π_t` (Proposition 2), equality of their average speeds (Lemma 2), finite-step upper and lower parabolic sandwich bounds, and Theorem 3.
  - `MainTheorem.lean`: Theorem 1 (`main-parabola`) establishing the ACSF parabola soliton, explicit `O((T a^{2/3} + a^{-2/3}) log(n / a) / n^{1/3})` finite-`n` distance bound, uniform `n → ∞` convergence, and the unimodular rational-axis extension.

## Source-to-Lean Correspondence

| Compiled source item (`arXiv:2402.15787v1`) | Lean declaration(s) in `Papers.arxiv_2402_15787` |
|:--- |:--- |
| Theorem (, `grid-peeling.tex:245–269`) & rational-axis extension (`Section 1`) | `thm_mainParabola`, `abs_peelCurveFine_sub_parabolaACSF_le`, `tendsto_peelCurveFine_parabolaACSF`, `isAffineCurveShorteningFlow_parabolaACSF`, `deriv_time_parabolaACSF`, `rationalAxisParabola_acsf_and_peeling` |
| Theorem (, `grid-peeling.tex:758–762`) | `thm_reproduce`, `peelIter_period_gridParabolaInt`, `peelCurve_period_gridParabolaInt`, `hasAverageSpeed_gridParabolaInt` |
| Proposition (, `grid-peeling.tex:805–818`) | `prop_parity`, `slopeOneMidpoint_slope`, `even_horizPeriod_iff` |
| Lemma (, `grid-peeling.tex:872–882`) | `lem_period_Pt`, `periodShear_image_centeredGrid`, `gridParabola_add_horizPeriod`, `refParabola_add_horizPeriod` |
| Observation (, `grid-peeling.tex:889–893`) | `peelStep_mono`, `peelIter_mono`, `peelStep_mono_and_isUpwardClosed` |
| Lemma (limiting speed of `P_t` and `Π_t`, `grid-peeling.tex:898–900`) | `lem_speed_grid_eq_ref`, `hasAverageSpeed_refParabolaInt` |
| Lemma (, `grid-peeling.tex:965–973`) | `horizPeriod_isEquivalent`, `tendsto_horizPeriod_div_cube` |
| Lemma (, `grid-peeling.tex:1022–1038`) | `abs_triangleVecSum_fst_sub_le`, `abs_triangleVecSum_snd_sub_le`, `abs_horizPeriod_sub_le`, `exists_triangleVecSum_and_horizPeriod_sub_le`, `triangleVecSum_fst_sub_isBigO`, `triangleVecSum_snd_sub_isBigO`, `horizPeriod_sub_isBigO` |
| Proposition (, `grid-peeling.tex:1058–1061`) | `prop_offsetReference`, `abs_gridParabola_sub_refParabola_le`, `abs_gridParabolaInt_sub_refParabolaInt_le` |
| Definition (average speed, `grid-peeling.tex:1201–1225`) | `vShift`, `lowerShiftSet`, `upperShiftSet`, `lowerAvgSpeed`, `upperAvgSpeed`, `HasAverageSpeed` |
| Theorem (, `grid-peeling.tex:1242–1258`) | `thm_averageSpeed`, `peelCurve_parabola_lower_sandwich`, `peelCurve_parabola_upper_sandwich`, `hasAverageSpeed_parabola_of_gt_one` |
| Proposition (, `grid-peeling.tex:1272–1280`) | `prop_invariant_translations`, `lowerAvgSpeed_comp_add_int`, `upperAvgSpeed_comp_add_int`, `lowerAvgSpeed_add_const`, `upperAvgSpeed_add_const`, `lowerAvgSpeed_comp_neg`, `upperAvgSpeed_comp_neg` |
| Definition (strip and extended strip, `grid-peeling.tex:1413–1422`) | `stripLeft`, `stripRight`, `stripWidth`, `extStripLeft`, `extStripRight`, `intStripLeft`, `intStripRight`, `intExtStripLeft`, `intExtStripRight` |
| Observation (, `grid-peeling.tex:1428–1443`) | `obs_simpleproperties` |
| Lemma (, `grid-peeling.tex:1475–1501`) | `lem_predict` |
| Proposition (, `grid-peeling.tex:1761–1766`) | `prop_leftEndpoints` |
| Alternative formulas for `H_t` (Appendix A, `grid-peeling.tex:1925–2058`) | `horizPeriod_eq_primSum`, `horizPeriod_eq_sum_divisors_mul_totient`, `horizPeriod_eq_sum_div_gcd` |
| Lemma (, `asymptotic-triangle.tex:71–79`) | `abs_primTriangleVecSum_fst_sub_le`, `abs_primTriangleVecSum_snd_sub_le`, `abs_primTriangleVecSum_fst_sub_le_of_two_le`, `abs_primTriangleVecSum_snd_sub_le_of_two_le`, `primTriangleVecSum_fst_sub_isBigO`, `primTriangleVecSum_snd_sub_isBigO` |
| Proposition (, `grid-peeling.tex:2145–2169`) | `IsParabolaGridPeriod`, `parabolaHorizPeriod`, `parabolaHorizPeriod_of_mod_four_eq_zero`, `parabolaHorizPeriod_of_mod_four_eq_two`, `parabolaHorizPeriod_of_otherwise`, `isLeast_isParabolaGridPeriod` |
| Proposition (, `grid-peeling.tex:2420–2426`) | `lowerAvgSpeed_quad_add_two_mul`, `upperAvgSpeed_quad_add_two_mul`, `hasAverageSpeed_quad_add_two_mul_iff`, `lowerAvgSpeed_quad_neg_linear`, `upperAvgSpeed_quad_neg_linear`, `hasAverageSpeed_quad_neg_linear_iff` |

## Build & Verification

- `lake build PaperLib.Geometry.AffineDifferentialGeometry.CurveShortening`
- `lake exe axioms --module 'Papers.arxiv_2402_15787'`
- `lake exe axioms --module PaperLib.Geometry.AffineDifferentialGeometry.CurveShortening`
