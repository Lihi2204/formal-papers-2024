# Causal Discontinuity of Morse Spacetimes (`arXiv:2402.16571v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below reference the compiled text of `main.tex`
(`arXiv:2402.16571v1`, Lucas Dahinden and Liang Jin, *"On the causal discontinuity of Morse
spacetimes"*).

### 1. Characteristic polynomial sign and discriminant in 2D (`subsec:TwoDim`, `main.tex:436`)

- **Source statement (`main.tex:434--438`)**: For
  `A_± = -[cos(±θ), -sin(±θ); sin(±θ), cos(±θ)] * diag(1, b)`, line 436 writes the characteristic
  polynomial as `b - λ cos θ (b + 1) + λ²` with discriminant `cos² θ (b + 1) - 4 b`.
- **Note**:
  1. `tr(A_±) = -(b + 1) cos θ`, so the characteristic polynomial of `A_±` is
     `λ² + (b + 1) cos θ · λ + b` (whereas `b - λ cos θ (b + 1) + λ²` is the characteristic
     polynomial of `-A_±`).
  2. The discriminant of `λ² ± (b + 1) cos θ · λ + b` is `(b + 1)² cos² θ - 4 b`, missing the
     square on `(b + 1)` in line 436 (the AM--GM threshold on line 437 uses `(b + 1)²` implicitly).
- **Lean counterexample**: `Papers.arxiv_2402_16571.erratum_twoDim_charpoly_sign_false` and
  `Papers.arxiv_2402_16571.erratum_twoDim_discriminant_missing_sq_false` (in
  `Papers/arxiv_2402_16571/TwoDim.lean`), instantiated at `θ = π / 4` and `b = 8` (where the
  printed expression evaluates to `9 / 2 - 32 = -55 / 2 < 0`, while the actual discriminant is
  `17 / 2 > 0`).
- **Formalized statement**: `Papers.arxiv_2402_16571.charpoly_twoDimTiltMatrix`,
  `Papers.arxiv_2402_16571.charpoly_neg_twoDimTiltMatrix`, and
  `Papers.arxiv_2402_16571.twoDimTiltDiscriminant` in `Papers/arxiv_2402_16571/TwoDim.lean`.

### 2. Future inclusion `I⁺(p) ⊆ Ω⁺` in the proof of `lem:IplusInclusion` (`main.tex:710`)

- **Source statement (`main.tex:710`)**: In the proof of `lem:IplusInclusion`, the text states:
  *"On the other hand, the future of `p` is contained in `Ω⁺`."*
- **Note**: At `b = 8`, the point `p = (-(√2 - 1), 0, 1, 0)` lies on `∂Ω⁺` (the `y = 1`
  projection of the boundary `∂Ω̂⁺(8)`), and future-timelike trajectories from `p` can immediately
  exit `Ω̂⁺(8)` into the complement `Ccal` (and even to `y₁ > 1`). In particular, `I⁺(p) ⊈ Ω̂⁺(8)`.
- **Lean counterexample**: `Papers.arxiv_2402_16571.erratum_morseFuture_not_subset_omegaHatPlusSet`
  (in `Papers/arxiv_2402_16571/FutureInclusion.lean`) proves `¬ (morseFuture 𝓘(ℝ, E4) (morseFun4D 8)
  2 pPoint4D ⊆ omegaHatPlusSet 8)` via the explicit future-timelike segment
  `γ(t) = p + t (-1 / 5, 3 / 20, 11 / 10, 0)` on `[0, 1]`.
- **Amended argument**: `Papers.arxiv_2402_16571.exists_mem_omegaHatPlusSet_of_isMorseFutureArcOn_pPoint4D`
  and `Papers.arxiv_2402_16571.iplus_inclusion_all_b` (in
  `Papers/arxiv_2402_16571/FutureInclusion.lean`) prove `I⁺(p) ⊆ I⁺(q)` cleanly without assuming
  `I⁺(p) ⊆ Ω̂⁺(b)`: every future-timelike arc from `p` must enter `Ω̂⁺(b)` on some nontrivial
  initial subinterval `(s₀, t₁]`, where `Ω̂⁺(b) ⊆ I⁺(q)` holds for all `b : ℝ`.

### 3. Past disjointness `I⁻(q) ∩ I⁻(p) = ∅` (`subsec:PoinsOfDiscontinuity`, `main.tex:748`)

- **Source statement (`main.tex:748`)**: Immediately after `lem:IminusExclusion` (`I⁻(q) ⊈ I⁻(p)`),
  the text states: *"We will even show that the intersection `I⁻(q) ∩ I⁻(p)` is empty."*
- **Note**: On `(ℝ⁴, morseFun4D b, ζ = 2)`, `I⁻(q) ∩ I⁻(p)` is nonempty for all `b ≥ 8`
  (and in fact for all `b > 0`), because future-timelike curves starting high along the `x₂`-axis
  can move toward `x₁` arbitrarily fast while `x₂` decreases and `y₁` increases from `0` to `1`.
  Only `I⁻(q) ⊈ I⁻(p)` holds (and only `I⁻(q) ⊈ I⁻(p)` is needed for `thm:main`).
- **Lean counterexample**:
  - At `b = 8`: `Papers.arxiv_2402_16571.erratum_morsePast_q_inter_morsePast_p_nonempty_eight`
    (in `Papers/arxiv_2402_16571/PastExclusion.lean`), witnessing `(0, 100, 0, 0) ∈ I⁻(q) ∩ I⁻(p)`
    via explicit 4-segment piecewise future-timelike trajectories.
  - For all `b ≥ 8`: `Papers.arxiv_2402_16571.erratum_morsePast_q_inter_morsePast_p_nonempty_of_ge_eight`
    (in `Papers/arxiv_2402_16571/Main.lean`), witnessing `(0, 2 e^b / (10 b), 0, 0) ∈ I⁻(q) ∩ I⁻(p)`
    via linear segments and `gradFlow4D`.
- **Formalized statement**: `Papers.arxiv_2402_16571.lem_IminusExclusion` and
  `Papers.arxiv_2402_16571.lem_IminusExclusionB8` (in `Papers/arxiv_2402_16571/PastExclusion.lean`)
  establish `I⁻(q) ⊈ closure (I⁻(p))` (hence `I⁻(q) ⊈ I⁻(p)`) for all `b ≥ 8` on both `ℝ⁴` and
  `FlatClosedBall 3`.

### 4. Domain restriction `1 < a` and quantifier order in `lem:HyperbolicBarrier` (`main.tex:821--825, 882`)

- **Source statement (`main.tex:821--825`)**: `lem:HyperbolicBarrier` states: *"For any `ε > 0`
  small enough there is `b` large enough such that for any `a` and for `β = (1 + ε) / b` the
  curve `(t, β √(1 + a t²))`, `t ∈ [0, ∞)` is a spacelike barrier."*
- **Note**:
  1. **Domain condition `1 < a`**: Line 822 quantifies *"for any `a`"*, whereas the proof at
     `main.tex:882` fixes `a > 1`. Without `a > 1` (for example at `a = 0`), the quartic polynomial
     in `eq:ConfirmHyperbolicBarrier` reduces to `-t² - (b² β⁴ - (b² + 4 b + 1) β² + 1)`, which is
     strictly negative for sufficiently large `t ≥ 0` for every `b > 0` and `ε > 0`.
  2. **Reversed `b`-before-`a` quantifier order**: Even with `a > 1`, line 822 writes *"there is
     `b` large enough such that for any `a`"*, whereas line 882 fixes `a > 1` before taking
     `b → ∞`. Choosing `b₀` uniformly before `a > 1` fails for every `ε > 0` and `b₀ : ℝ`:
     taking `b = max b₀ 1` and `a = max 2 (2 b²)` forces the `t⁴` coefficient `K₄` of
     `confirmHyperbolicBarrierPoly b a ((1 + ε) / b) t` to satisfy
     `K₄ ≤ -a (a (1 + ε)² (2 (1 + ε)² - 1) + 1) < 0`, so for large `t ≥ 0` the curve fails both
     `IsNegBarrierVec` and `IsProjSpacelike`.
- **Lean counterexample**: `Papers.arxiv_2402_16571.erratum_hyperbolicBarrier_a_zero` (at `a = 0`)
  and `Papers.arxiv_2402_16571.erratum_hyperbolicBarrier_uniform_b_false` (reversed `b`-before-`a`
  quantifier order), both in `Papers/arxiv_2402_16571/HorizontalBarrier.lean`.
- **Formalized statement**: `Papers.arxiv_2402_16571.lem_HyperbolicBarrier` (in
  `Papers/arxiv_2402_16571/HorizontalBarrier.lean`), which fixes `1 < a` and `0 < ε` first and then
  produces a threshold `b₀` valid for all `b ≥ b₀` and `t ≥ 0` at that fixed `(a, ε)`.

### 5. Boundary barrier property of `∂Ω⁺` and `sec:B8` quadratic ansatz (`main.tex:603--605, 665, 750, 911, 1037--1043`)

- **Source statement (`main.tex:603--605, 665, 750, 911, 1037--1043`)**: The paper identifies `∂Ω⁺`
  with the discriminant locus `Δ(b, t, x) = 0` (`x_{+-}`), treats `∂Ω⁺` as a non-timelike positive
  barrier whose tangent space coincides with the lightlike hyperplane (`ll. 603, 665, 750, 911`),
  and in `sec:B8` (`ll. 1037--1043`) tests the quadratic ansatz `g(t) = x_{+-}(8, t) + a(t + 0.1)²`
  on `[-0.1, 0]`, stating that for small `a > 0` (such as `a = 1`) the quadratic form
  `eq:Criterion3` is positive on all of `[-0.1, 0]`.
- **Note**:
  1. The curve `Δ = 0` (`x_{+-}`) is the envelope where the two non-timelike directions `v_±`
     coincide at `-B / A`, not a solution of `x'(t) = -B / A`. At `b = 8` and `t = -0.1`,
     `x'_{+-}(-0.1) < 0.1 < -B / A`, so `(1, x'_{+-}(-0.1))` is strictly `C₁`-timelike and is
     not a barrier vector.
  2. Since `(t + 0.1)²` vanishes to second order at `t = -0.1`, `g(-0.1) = x_{+-}(8, -0.1)` and
     `g'(-0.1) = x'_{+-}(8, -0.1)` for every `a : ℝ`, so `eq:Criterion3` is strictly negative at
     `t = -0.1` for every `a : ℝ` (including `a = 1`).
- **Lean counterexample**: `Papers.arxiv_2402_16571.erratum_omegaPlusBoundary_timelike` and
  `Papers.arxiv_2402_16571.erratum_b8_quad_interp_not_barrier` (in
  `Papers/arxiv_2402_16571/HorizontalBarrier.lean`).
- **Amended argument**:
  - `Papers.arxiv_2402_16571.lem_BreachTheGap` (in `Papers/arxiv_2402_16571/GapInterpolation.lean`)
    constructs an explicit `√`-type interpolation barrier matching the exact slope `-B / A` at
    `t = -0.1` for large `b`.
  - `Papers.arxiv_2402_16571.lem_IminusExclusionB8` and
    `Papers.arxiv_2402_16571.lem_IminusExclusion_ge_eight` (in
    `Papers/arxiv_2402_16571/PastExclusion.lean`) establish past exclusion for all `b ≥ 8` directly
    using the global `C¹` homogeneous quadratic Lyapunov barrier `lyapPhi`.

### 6. Coefficient and sign typos in `eq:HoelderVectorField` (`main.tex:913`)

- **Source statement (`main.tex:913`)**: Equation `eq:HoelderVectorField` writes
  `v = (-B - D) / A = (-x t (G - 2(b + 1)) - D) / (8 t² - (1 + t²) G) =
  (x t (2 b + 1 - b² x² - t²) + D) / (t⁴ + t² x² b² + x² b² - 6 t² + 1)`.
- **Note**:
  1. **Coefficient `2(b + 1)` vs. `4(b + 1)` in Fraction 2**: By `eq:Criterion3` (`main.tex:778`),
     `B = x t (G - 4(b + 1))`, so `-B` is `-x t (G - 4(b + 1)) = x t (4 b + 3 - b² x² - t²)`,
     with `4(b + 1)` rather than `2(b + 1)` (the transversality calculation at `main.tex:987, 992`
     correctly uses `-4(b + 1)`).
  2. **Sign discrepancy in Fraction 3 (`+ D` without negating `x t (...)`)**: Since
     `8 t² - (1 + t²) G = A = -(t⁴ + t² x² b² + x² b² - 6 t² + 1)`, Fraction 2 equals
     `(-x t (2 b + 1 - b² x² - t²) + D) / (-A)`. Fraction 3 negates both `-D` to `+D` and `A` to
     `-A`, but fails to negate `x t (2 b + 1 - b² x² - t²)`. Hence Fraction 3 disagrees with
     Fraction 2 whenever `A ≠ 0` and `x t (2 b + 1 - b² x² - t²) ≠ 0`, and disagrees with
     Fraction 1 whenever `A ≠ 0` and `B ≠ x t (2 b + 1 - b² x² - t²)`. At `(b, t, x, D) =
     (8, -1/10, 1/10, 0)`, all three fractions evaluate to pairwise distinct values `687 / 3173`,
     `327 / 3173`, and `-327 / 3173`.
- **Lean counterexample**: `Papers.arxiv_2402_16571.erratum_hoelderVectorField_num_ne`,
  `Papers.arxiv_2402_16571.erratum_hoelderVectorField_third_fraction_ne_of`, and
  `Papers.arxiv_2402_16571.erratum_hoelderVectorField_third_fraction_ne` (in
  `Papers/arxiv_2402_16571/HorizontalBarrier.lean`).
- **Amended definition**: `Papers.arxiv_2402_16571.horizQuadB` and
  `Papers.arxiv_2402_16571.eq_Criterion3` in `Papers/arxiv_2402_16571/HorizontalBarrier.lean`.

### 7. Lightlike and spacelike cases of `lem:CriterionC1` / `lem:CriterionC2` on `∂Ω` (`main.tex:543--550, 563--570, 587--592, 669--672`)

- **Source statement (`main.tex:543--550, 563--570, 587--592, 669--672`)**:
  - `lem:CriterionC1` (`main.tex:543--550`) and `lem:CriterionC2` (`main.tex:563--570`) state
    lightlike and spacelike characterizations of `v ∈ T ℝ² × {1}` for `C₁^± = Dπ C_ϱ^±` without
    restricting `(x₁, x₂)` to `Ccal` (`ρ` spacelike).
  - Line 591 asserts that when `ρ` is `C^±_ϱ`-lightlike (`(x₁, x₂) ∈ ∂Ω`), *"the tangent space
    splits into positive and negative time-vectors and lightlike barrier vectors (and there are no
    spacelike vectors)"*.
  - Line 672 asserts that at the `x₁`-axis boundary apices `(±(√2 ± 1), 0) ∈ ∂Ω`, *"the vertical
    vector is the only barrier vector (and lightlike)"*.
- **Note**: On `∂Ω`, `ρ` lies on `∂C^±_ϱ`, so an affine preimage line `v + ℝ · ρ` can be
  asymptotically tangent to `C^±_ϱ` at infinity without intersecting `∂C^±_ϱ` at any finite
  `s ∈ ℝ`. Specifically, at each `x₁`-axis boundary apex `(x₁, 0)` with `x₁ ∈ {±(√2 ± 1)}`:
  - `ρ(x₁, 0)` is `C^±_ϱ`-lightlike (`IsQuotientLightlike b 2 (rhoVec x₁ 0) (rhoVec x₁ 0)`),
  - the vertical tangent vector `v = (0, 1)` satisfies both the `lem:CriterionC1` lightlike angle
    condition and the `lem:CriterionC2` lightlike quadratic equality,
  - yet every affine preimage `(0, 1, 0) + s · ρ(x₁, 0)` (`s ∈ ℝ`) is strictly `C^±_ϱ`-spacelike
    (`projQuadA2 = 0`, `projQuadB1 = 0`, `projQuadA0 = x₁² + 1 > 0`), so `v` is `C₁`-spacelike
    and not `C₁`-lightlike. Thus spacelike vectors exist on `∂Ω`, and the unguarded lightlike and
    spacelike equivalences of `lem:CriterionC1` and `lem:CriterionC2` fail on `∂Ω`.
- **Lean counterexample**: `Papers.arxiv_2402_16571.erratum_criterionC1_C2_lightlike_false` (in
  `Papers/arxiv_2402_16571/ChartProjection.lean`) and
  `Papers.arxiv_2402_16571.erratum_vertical_not_lightlike_at_x1_apices` (in
  `Papers/arxiv_2402_16571/OmegaRegions.lean`).
- **Formalized statement**:
  - `Papers.arxiv_2402_16571.criterionC1_lightlike_iff_of_spacelike`,
    `Papers.arxiv_2402_16571.criterionC1_spacelike_iff_of_spacelike`,
    `Papers.arxiv_2402_16571.criterionC2_lightlike_iff_of_spacelike`, and
    `Papers.arxiv_2402_16571.criterionC2_spacelike_iff_of_spacelike` (in
    `Papers/arxiv_2402_16571/ChartProjection.lean`) add the `Ccal` domain hypothesis
    `IsQuotientSpacelike b ζ (rhoVec x₁ x₂) (rhoVec x₁ x₂)`, while the timelike and non-timelike
    equivalences (`criterionC1_timelike_iff`, `criterionC1_nonTimelike_iff`,
    `criterionC2_timelike_iff`, `criterionC2_nonTimelike_iff`) and spacelike sufficiency
    (`criterionC1_spacelike_of_angle`, `criterionC2_spacelike_of_gt`) hold unconditionally.
  - `Papers.arxiv_2402_16571.vertical_nonTimelike_at_x1_apices` (in
    `Papers/arxiv_2402_16571/OmegaRegions.lean`) proves the valid non-timelike and quadratic
    equality properties of `(0, 1)` at the `x₁`-axis apices.

## Source & Attribution

- **Title**: *On the causal discontinuity of Morse spacetimes*
- **Author(s)**: Lucas Dahinden, Liang Jin
- **Copyright**: Copyright © 2024 Lucas Dahinden, Liang Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16571 (`arXiv:2402.16571v1`); DOI: https://doi.org/10.4310/ATMP.250611221012; Advances in Theoretical and Mathematical Physics, Vol. 29, Issue 2 (2025), pp. 445-483 (Rank #132)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, intermediate lemmas, propositions, theorems, and
corollaries of `main.tex` (`arXiv:2402.16571v1`) inside
`namespace Papers.arxiv_2402_16571`, exported via `Papers/arxiv_2402_16571.lean`, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

- **Main results (`Main.lean`)**: `lem_zetatheta`, `lem_IplusInclusion`, `thm_main_of_ge_eight`,
  `thm_main`, `thm_B8`, and the refutation `cor_not_bordeSorkinConjecture` of
  `Lorentzian.BordeSorkinConjecture`, established both on the local Euclidean chart
  `(ℝ⁴, morseFun4D b, ζ = 2)` and on the compact connected smooth manifold with boundary
  `(FlatClosedBall 3, morseFun4DBall b, ζ = 2)` for all `b ≥ 8`.
- **Formalization notes & repairs (`## Formalization Notes`)**: Seven compiled source discrepancies (in 2D characteristic
  polynomial/discriminant formulas, `I⁺(p) ⊆ Ω⁺`, `I⁻(q) ∩ I⁻(p) = ∅`, `1 < a` and quantifier
  order in `lem:HyperbolicBarrier`, timelikeness of `∂Ω⁺` and the `sec:B8` quadratic ansatz at
  `t = -0.1`, the `eq:HoelderVectorField` numerator coefficient and third-fraction sign, and the
  `Ccal`-restricted lightlike/spacelike cases of `lem:CriterionC1` / `lem:CriterionC2` on `∂Ω`) are
  accompanied by compiling Lean counterexamples and repaired proofs.

## Module Overview

| Source Section / Label | Module (`Papers/arxiv_2402_16571/`) | Key Declarations |
|:--- |:--- |:--- |
| §1 (`thm:main`, `thm:B8`, Borde--Sorkin) | [`Main.lean`](Papers/arxiv_2402_16571/Main.lean) | `thm_main`, `thm_main_of_ge_eight`, `thm_B8`, `thm_main_flatClosedBall`, `cor_not_bordeSorkinConjecture` |
| §2.1–2.2 (`def:g`, `lem:zetatheta`, `def:CausalContinuity`) | [`Main.lean`](Papers/arxiv_2402_16571/Main.lean) (via `MorseSpacetime`) | `lem_zetatheta`, `IsMorseReflective`, `IsMorseCausallyContinuous`, `BordeSorkinConjecture` |
| §2.3 (`subsec:TwoDim`) | [`TwoDim.lean`](Papers/arxiv_2402_16571/TwoDim.lean) | `twoDimMorseFun`, `twoDimTiltMatrix`, `twoDimTiltDiscriminant`, `twoDimLogSpiral`, `isMorseFutureArcOn_enters_horizontalCone`, `isMorseFutureArcOn_exits_verticalCone` |
| §3.1 (`subsec:PlaneProjection`, `lem:CriterionC1`, `lem:CriterionC2`, `def:barrier`) | [`Model4D.lean`](Papers/arxiv_2402_16571/Model4D.lean), [`ChartProjection.lean`](Papers/arxiv_2402_16571/ChartProjection.lean) | `morseFun4D`, `morseFun4DBall`, `radialQuotient`, `projAffine`, `criterionC1_*`, `criterionC2_*`, `criterionC1_*_iff_of_spacelike`, `criterionC2_*_iff_of_spacelike`, `erratum_criterionC1_C2_lightlike_false`, `IsPosBarrierVec`, `IsNegBarrierVec`, `barrier_crossing_*` |
| §3.2 (`subsec:DefineOmega`, `eq:RhoOnCone`) | [`OmegaRegions.lean`](Papers/arxiv_2402_16571/OmegaRegions.lean) | `rhoOnConePoly`, `omegaPlusSet`, `omegaMinusSet`, `omegaBoundarySet`, `calCSet`, `contractibleSpace_omegaPlusSet`, `contractibleSpace_omegaMinus*`, `isPathConnected_calCSet`, `not_simplyConnectedSpace_calCSet`, `vertical_nonTimelike_at_x1_apices`, `erratum_vertical_not_lightlike_at_x1_apices`, `underlineBeta`, `overlineBeta`, `tendsto_mul_underlineBeta` |
| §3.3 (`lem:IplusInclusion`) | [`FutureInclusion.lean`](Papers/arxiv_2402_16571/FutureInclusion.lean) | `omegaHatPlusSet`, `iplus_inclusion_all_b`, `iplus_inclusion_flatClosedBall`, `erratum_morseFuture_not_subset_omegaHatPlusSet` |
| §3.3 (`lem:IminusExclusion`) & §4 (`lem:IminusExclusionB8`) | [`PastExclusion.lean`](Papers/arxiv_2402_16571/PastExclusion.lean), [`Main.lean`](Papers/arxiv_2402_16571/Main.lean) | `lyapPhi`, `lyapInvarSet`, `pastWitness4D`, `lem_IminusExclusion`, `lem_IminusExclusionB8`, `erratum_morsePast_q_inter_morsePast_p_nonempty_of_ge_eight` |
| §3.4–3.6 (`subsec:horizontal`, `lem:HyperbolicBarrier`, `lem:FloatAway`, `lem:BreachTheGap`) | [`HorizontalBarrier.lean`](Papers/arxiv_2402_16571/HorizontalBarrier.lean), [`GapInterpolation.lean`](Papers/arxiv_2402_16571/GapInterpolation.lean) | `eq_Criterion3`, `xPlusMinus`, `eq_BoxEstimate`, `hyperbolicBarrier`, `lem_HyperbolicBarrier`, `erratum_hyperbolicBarrier_a_zero`, `erratum_hyperbolicBarrier_uniform_b_false`, `erratum_omegaPlusBoundary_timelike`, `erratum_b8_quad_interp_not_barrier`, `erratum_hoelderVectorField_num_ne`, `erratum_hoelderVectorField_third_fraction_ne`, `lem_FloatAway`, `horiz_transversality_ge_eight`, `lem_BreachTheGap` |
| §5 (`sec:appendix`) | [`Main.lean`](Papers/arxiv_2402_16571/Main.lean) | `gradFlow4D`, `morseArcLength_eq_iff_ae_eq_smul_mgradient`, `prop_morseArcLength_gradFlow4D_eq_max`, `prop_gradFlow4D_reparam_geodesic`, `cor_morseUnitGradField_geodesic_4d` |

## Upstream Prerequisites

- `PaperLib.Analysis.ODE.SqrtDrift`: square-root drift ODE existence (`ODE.exists_drift_sol_of_sqrt_bound_of_lipschitz`).
- `PaperLib.Geometry.Lorentzian.MorseSpacetime.{Basic,Causality,GradientGeodesic}`: Morse–Lorentzian metrics, `FlatClosedBall`, causal continuity predicates, `Lorentzian.BordeSorkinConjecture`, arc-length upper bound, and normalized gradient geodesics.
