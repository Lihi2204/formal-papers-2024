# Formalization of `arXiv:2404.08349`

Formalization in Lean 4 of *On some relations between the Perimeter, the Area and the Visual Angle of a Convex Set* by Joaquim Bruna, Julià Cufí, and Agustí Reventós (`arXiv:2404.08349`, *Advances in Geometry*, DOI: `10.1515/advgeom-2024-0036`).

## Scope

This formalization covers every compiled definition, theorem, corollary, remark, and explicit example in `arxiv-org.tex` (Sections 1–5) for planar compact convex sets with `C²` strictly convex boundary, represented on the canonical carrier `Geometry.SupportConvexCurve` (support function `h : ℝ → ℝ` with `h + h'' > 0`). All declarations live inside `namespace Papers.arxiv_2404_08349`, and every proof is verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2404.08349.lean` | Root umbrella re-exporting all submodules |
| `Papers/arxiv-2404.08349/Defs.lean` | Core geometric and Fourier definitions: directional width `width`, `HasConstantWidth`, `translate`, `visualAngle`, `isotopicPoint`, `isotopicSet`, `isotopicLength`, `isotopicArea`, `IsIsotopicCircle`, circle parametrizations `(R, φ)` and `(R, θ)`, real Fourier amplitudes `fourierAmpSq`, and Hurwitz functions `hurwitzG` |
| `Papers/arxiv-2404.08349/VisualAngle.lean` | Geometry of visual angles, isoptic bijection `isotopicPoint_bijOn`, ball bound `visualAngle_le_two_arcsin`, and fundamental equations for `supportVisualAngle` and isotopic circles |
| `Papers/arxiv-2404.08349/FourierIsoptic.lean` | Parseval identities for support functions, CGR isoptic area Fourier series (`hasSum_isotopicArea`, `hasSum_isotopicArea_mul_sin_half_sq`), Hurwitz trigonometric identities, and area translation/circle formulas |
| `Papers/arxiv-2404.08349/CroftonFormula.lean` | Isoptic area derivative `hasDerivAt_isotopicArea`, Jacobian change-of-variables `integral_compl_body_eq_integral_deriv_isotopicArea`, and classical Crofton formula `crofton_formula` (Eq. `(1.1)`) |
| `Papers/arxiv-2404.08349/CroftonUniqueness.lean` | Test family `testCurve` (`p(φ) = 1 + t cos(m φ)`), Fourier/area/perimeter evaluations, and uniqueness of Crofton's function `crofton_uniqueness` (Theorem 2.1) |
| `Papers/arxiv-2404.08349/Asymptotics.lean` | Uniform asymptotic limits of `R w(R, φ)` and `R w_φ(R, φ)`, Theorems 3.1–3.2, Corollary 3.3, Remark 1, and polar-coordinate asymptotic formulas (Eqs. `(1.2)`, `(1.3)`, `(1.4)`) |
| `Papers/arxiv-2404.08349/ConstantWidth.lean` | Isoptic length formula (Eq. `(4.1)`), `lim L(α) sin α`, `lim F(α) sin² α`, polar isoperimetric rigidity, and Theorem 4.1 characterizing constant-width convex sets |
| `Papers/arxiv-2404.08349/IsotopicCircles.lean` | Green's periodicity and rational-angle classification, `C_{π/2}` Fourier characterization, explicit non-disc/non-ellipse example `exampleNonEllipse`, and Theorems 5.1–5.3 with exact identities `(5.2)` and `(5.4)` |

## Result Correspondence

- **Eq. `(1.1)` (Classical Crofton formula)**: `Papers.arxiv_2404_08349.crofton_formula`
- **Theorem 2.1**: `Papers.arxiv_2404_08349.crofton_uniqueness`
- **Eqs. `(1.2)`, `(1.3)`, `(1.4)` & Remark 1**: `Papers.arxiv_2404_08349.tendsto_mul_polarVisualAngle`, `Papers.arxiv_2404_08349.tendsto_mul_integral_polarVisualAngle`, `Papers.arxiv_2404_08349.tendsto_integral_sq_sub_deriv_sq_polarVisualAngle`, `Papers.arxiv_2404_08349.tendsto_area_polar_of_isCentrallySymmetric`
- **Theorem 3.1**: `Papers.arxiv_2404_08349.tendsto_mul_integral_supportVisualAngle`
- **Theorem 3.2**: `Papers.arxiv_2404_08349.tendsto_integral_sq_sub_deriv_sq_supportVisualAngle`
- **Corollary 3.3**: `Papers.arxiv_2404_08349.tendsto_area_of_isCentrallySymmetric`
- **Eq. `(4.1)` & Theorem 4.1**: `Papers.arxiv_2404_08349.isotopicLength_eq_integral_sqrt_speedSq`, `Papers.arxiv_2404_08349.tendsto_isotopic_isoperimetric_ratio_iff_hasConstantWidth`
- **Section 5 `C_{π/2}` family & explicit example**: `Papers.arxiv_2404_08349.isIsotopicCircle_pi_div_two_iff`, `Papers.arxiv_2404_08349.exists_h_sq_add_shift_eq_const_iff_fourierCoeffOn`, `Papers.arxiv_2404_08349.exampleNonEllipse`, `Papers.arxiv_2404_08349.exampleNonEllipse_isIsotopicCircle`, `Papers.arxiv_2404_08349.exampleNonEllipse_not_isCircle`, `Papers.arxiv_2404_08349.exampleNonEllipse_not_ellipse`
- **Theorem 5.1**: `Papers.arxiv_2404_08349.isCircle_of_hasConstantWidth_of_isIsotopicCircle`
- **Eq. `(5.2)` & Theorem 5.2**: `Papers.arxiv_2404_08349.isotopicCircle_area_identity`, `Papers.arxiv_2404_08349.area_le_of_isIsotopicCircle`
- **Eq. `(5.4)` & Theorem 5.3**: `Papers.arxiv_2404_08349.isotopicCircle_perimeter_fourier`, `Papers.arxiv_2404_08349.isotopicCircle_perimeter_identity`, `Papers.arxiv_2404_08349.perimeter_le_of_isIsotopicCircle`

## Source & Attribution

- **Title**: *On some relations between the Perimeter, the Area and the Visual Angle of a Convex Set*
- **Author(s)**: J.Bruna, J.Cufí, A.Reventós (Joaquim Bruna, Julià Cufí, Agustí Reventós)
- **Copyright**: Copyright © 2024 J.Bruna, J.Cufí, A.Reventós (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.08349v1 (`arXiv:2404.08349v1`); DOI: https://doi.org/10.1515/advgeom-2024-0036; Advances in Geometry
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two minor typographical discrepancies in `arxiv-org.tex` (`arXiv:2404.08349v1`) affect intermediate equations used in Section 5, without affecting any numbered theorem, corollary, or remark of the paper:

1. **Section 5, Fourier condition for `C_{π/2}` (`arxiv-org.tex:608`, `arXiv:2404.08349v1`)**:
   - *Source text*: States that `p(φ)² + p(φ + π/2)²` is constant if and only if `c_k = 0` for all `k ≠ 2 + 4m` (`m ∈ ℤ`), omitting the exception `k = 0` (the constant Fourier mode `c₀ = R²/2 > 0`). (Line 601 also prints `p(φ)² + p(φ + π/2) = R²` without the exponent `2` on the second term, which is immediately corrected on line 606.)
   - *Counterexample*: `Papers.arxiv_2404_08349.erratum_sec5_fourier_zero_counterexample` (`Papers/arxiv-2404.08349/IsotopicCircles.lean`), proved under standard Lean axioms on the paper's own strictly convex curve `exampleNonEllipse` (which has isotopic circle `C_{π/2}` of radius `√43` centered at `0`, while its zeroth Fourier coefficient of `h²` is `43/2 ≠ 0`).
   - *Repair*: `Papers.arxiv_2404_08349.exists_h_sq_add_shift_eq_const_iff_fourierCoeffOn` (`Papers/arxiv-2404.08349/IsotopicCircles.lean`) states the sharp equivalence requiring `c_k = 0` for all `k ≠ 0` with `k ≢ 2 (mod 4)`.

2. **Section 5.2, Eq. `(5.1)` (`arxiv-org.tex:750`, `arXiv:2404.08349v1`)**:
   - *Source text*: In the proof of Theorem 5.2, Eq. `(5.1)` prints `2(k² + 1) cos²(α/2) + g_k(α)` instead of `2(k² - 1) cos²(α/2) + g_k(α)` (the paper uses the correct sign `2(μ² n² - 1) cos²(α/2)` eleven lines later in Eq. `(5.2)`, `arxiv-org.tex:761`).
   - *Counterexample*: `Papers.arxiv_2404_08349.erratum_eq_2602_counterexample` (`Papers/arxiv-2404.08349/CroftonUniqueness.lean`), proved under standard Lean axioms on the strictly convex curve `testCurve 2 (1/6)` at `α = π/2`, where the literal `2(k² + 1)` series differs from `F(α) sin²(α/2) - A` by `π / 36 > 0`.
   - *Repair*: `Papers.arxiv_2404_08349.hasSum_isotopicArea_mul_sin_half_sq` (`Papers/arxiv-2404.08349/FourierIsoptic.lean`) proves the exact identity with `2(k² - 1) cos²(α/2) + g_k(α)`, from which Eq. `(5.2)` (`isotopicCircle_area_identity`) and Theorem 5.2 (`area_le_of_isIsotopicCircle`) follow directly.
