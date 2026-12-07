# On Intrinsic Rotational Surfaces in the Lorentz-Minkowski Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Seher Kaya and Rafael López, *"On intrinsic rotational surfaces in the
Lorentz-Minkowski space"* (`arXiv:2411.19499v1`).

## Formalization Notes

This file records mathematical discrepancies found in the compiled TeX of Seher Kaya and Rafael
López, *"On intrinsic rotational surfaces in the Lorentz-Minkowski space"* (`arXiv:2411.19499v1`,
`smyth-surfaces-finalversion.tex`), together with the corresponding
Lean 4 counterexample theorems and sharp amended theorems in `namespace Papers.arxiv_2411_19499`.

### 1. Theorem 2.7 (Section 2, lines 471–503): Crossed-twist shape-operator self-adjointness

- **Paper statement**: Theorem 2.7 assumes an intrinsic rotational surface without open umbilic sets
  is timelike and satisfies Eq. (6) (`A = R_{-α} diag(λ₁, λ₂) R_α`) with `α` not an integer
  multiple of `π/2`, or spacelike and satisfies Eq. (7) (`A = G_{-α} diag(λ₁, λ₂) G_α`) with
  `α ≠ 0`, and concludes that `α` is constant and the surface has constant skew curvature or is a
  cylinder.
- **Note**: The shape operator `A` of any non-degenerate surface in `E₁³` is self-adjoint
  with respect to the induced metric, which in conformal coordinates `g = ρ² diag(δ, ε)` forces
  `a₂₁ = (δ ε) a₁₂` (`MainTheorem.lean: shapeOp_offDiag_relation`). By contrast,
  `R_{-α} diag(λ₁, λ₂) R_α` is symmetric (`a₂₁ = a₁₂`) while `G_{-α} diag(λ₁, λ₂) G_α` is
  skew-symmetric (`a₂₁ = -a₁₂`). Consequently, the surface-level hypothesis is vacuous on
  non-umbilic surfaces: no timelike intrinsic rotational surface can satisfy Eq. (6) where
  `sin(2 α(v)) ≠ 0`, and no spacelike surface can satisfy Eq. (7) where `α(v) ≠ 0`. On the
  other hand, the Codazzi–Gauss PDE system (Eqs. (19)–(20)) derived in the
  proof is genuinely non-vacuous and yields the claimed constancy of `α` and dichotomy between
  constant skew curvature and `ρ' = 0`.
- **Lean witness & repair**: `TwistTheorem.lean`:
  - Surface-level impossibility: `crossedTwist_timelike_impossible`, `crossedTwist_spacelike_impossible`.
  - Non-vacuous Codazzi–Gauss PDE theorem matching the paper's proof (Eqs. (19)–(20)):
    `crossedTwist_codazziGauss_timelike`, `crossedTwist_codazziGauss_spacelike`,
    with explicit non-vacuous curved and flat solutions in `exists_crossedTwist_codazziGauss_solution`.
  - Genuine surface-level generalized cylinder theorem for flat isoparametric surfaces:
    `isoparametric_flat_is_generalizedCylinder`.

### 2. Propositions 3.1 & 3.3 (Section 3, Eqs. (21) and (22), lines 517 & 542): Associate Weingarten transformation & twist shift `θ / 2`

- **Paper statement**: Proposition 3.1 (Eq. (21), line 517) writes
  `A^θ ∘ X^θ = R_θ A R_{-θ} ∘ X` for the spacelike associate surface `X^θ = cos θ X + sin θ X*`,
  and Proposition 3.3 (Eq. (22), line 542) writes `A^θ ∘ X^θ = G_θ A G_{-θ} ∘ X` for the
  timelike associate surface `X^θ = cosh θ X + sinh θ X*`; line 546 then uses these propositions to
  reduce a linear twist `α(v) = a v + c` to `c = 0`.
- **Note**: In conformal coordinates, the shape operator of `X^θ` transforms on the left as
  `A^θ = R_{-θ} A` (spacelike) and `A^θ = G_{-θ} A` (timelike), rather than by conjugation `R_θ A R_{-θ}`
  or `G_θ A G_{-θ}`. Because `A` is traceless, left multiplication satisfies
  `R_{-θ} (R_{-α} diag(λ, -λ) R_α) = R_{-(α + θ/2)} diag(λ, -λ) R_{α + θ/2}` (and identically with
  `G` in the timelike case). Thus, for `λ ≠ 0`, in the spacelike case the coordinate inequality
  `R_{-θ} A ≠ R_θ A R_{-θ}` holds whenever `3θ ∉ 2πℤ` (coinciding at `θ ≡ ±2π/3 mod 2π`), while
  the tangent-plane inequality `A R_{-θ} ≠ R_θ A R_{-θ}` holds whenever `θ ∉ 2πℤ`; in the timelike
  case both `G_{-θ} A ≠ G_θ A G_{-θ}` and `A G_{-θ} ≠ G_θ A G_{-θ}` hold whenever `sinh θ ≠ 0`.
  Meanwhile, the twist angle shifts by `θ / 2` (so setting `θ = -2 c` still achieves the `c = 0`
  reduction at line 546).
- **Lean witness & repair**:
  - Counterexamples: `spacelikeAssociate_ara_counterexample` (`SpacelikeAssociate.lean`),
    `timelikeAssociate_aga_counterexample` (`TimelikeAssociate.lean`).
  - Sharp theorems: `associateSpacelike_hasTwistOn`, `exists_associateSpacelike_zero_shift`
    (`SpacelikeAssociate.lean`); `associateTimelike_hasTwistOn`,
    `exists_associateTimelike_zero_shift` (`TimelikeAssociate.lean`).

### 3. Lemma 3.4 (Section 3, lines 554–564, Eqs. (24) and (25)): Omitted positive solutions for `ε = 1`

- **Paper statement**: For the conformal-factor ODE Eq. (24) (`ρ ρ'' - (ρ')² + ε e^{4 a u} = 0`)
  with `ε = 1`, Lemma 3.4 asserts that all positive solutions are given by Eq. (25):
  `ρ(u) = (e^{2 a u} / (2 B)) (-A e^{B u} + A⁻¹ e^{-B u}) = (e^{(2 a - B) u} / (2 A B)) (1 - A² e^{2 B u})`
  for `A, B > 0`.
- **Note**: Substituting `ρ(u) = e^{2 a u} y(u)` transforms Eq. (24) for `ε = 1` into
  the first-integral equation `(y')² - C y² = 1` (`C ∈ ℝ`). Equation (25) records only one
  sign branch of `C > 0` (positive on `u < -(\log A)/B`), omitting:
  1. the reversed-sign `C > 0` branch
     `-(e^{2 a u} / (2 B)) (-A e^{B u} + A⁻¹ e^{-B u}) = (e^{(2 a - B) u} / (2 A B)) (A² e^{2 B u} - 1)`
     on `u > -(\log A)/B`;
  2. the `C = 0` affine family `ρ(u) = e^{2 a u} (s u + c₀)` (`s ∈ {±1}`, `s u + c₀ > 0`);
  3. the `C < 0` trigonometric family `ρ(u) = e^{2 a u} (c₁ cos(μ u) + c₂ sin(μ u))`
     (`μ > 0`, `c₁² + c₂² = μ⁻²`).
  By contrast, for `ε = -1` the first integral is `(y')² - C y² = -1`, which forces `C > 0` and
  makes Lemma 3.4 complete without omissions.
- **Lean witness & repair**: `ConformalFactorODE.lean`:
  - Counterexamples: `conformalFactorODE_pos_omitted_solutions`.
  - Complete classifications: `IsOpenInterval.conformalFactorODE_neg_classification` (`ε = -1`),
    `IsOpenInterval.conformalFactorODE_pos_classification` (`ε = 1`).

### 4. Lemma 3.5 (Section 3.1, line 665): Extra `1 / A` factor in `x₃` for `B = -2a`

- **Paper statement**: For `B = -2a`, Lemma 3.5 prints
  `c(u) = -(e^{2 a u} / (4 a² A)) (e^{2 a u} / 4, 0, 1) - (A u / (4 a)) (1, 0, 0)`.
- **Note**: The third component has an extraneous factor `1 / A`; differentiating gives
  `c₃'(u) = -e^{2 a u} / (2 a A)` instead of `(ρ(u) E₁(u))₃ = -e^{2 a u} / (2 a)` whenever `A ≠ 1`.
  Theorem 3.6(3) (line 696) uses the correct coefficient `-e^{2 a u} / (4 a²)`.
- **Lean witness & repair**: `SpacelikeClassification.lean`:
  - Counterexample: `lemma35_neg2a_x3_erratum` (evaluated at `A = 2, a = 1, u = 0`).
  - Sharp theorem: `spacelikeBaseCurveNeg`, `lemma35_spacelikeBaseCurve_deriv`.

### 5. Theorems 3.6 & 3.9 (Sections 3.1 & 3.2.2, lines 674–702 and 864–897): Omitted `C = 0` and `C < 0` ZMC surface families

- **Paper statement**: Theorem 3.6 (spacelike) and Theorem 3.9 (timelike with `E₁` timelike, `E₂`
  spacelike) state that every intrinsic rotational ZMC surface with twist `α(v) = a v` (`a ≠ 0`) is
  congruent (up to homothety) to one of the three `C > 0` parametrizations (`B ≠ ±2a`, `B = 2a`,
  `B = -2a`).
- **Note**: The omitted `C = 0` and `C < 0` solutions of Lemma 3.4 for `ε = 1` integrate to
  genuine spacelike and timelike `(-1, 1)` intrinsic rotational ZMC surfaces with twist `a v` that
  are not homothetically Lorentz-congruent to any of the listed `C > 0` surfaces (the
  homothety-and-isometry invariant `(y'(u)² - 1) / y(u)²` equals `B² > 0` for all listed surfaces
  vs. `0` and `-μ² < 0` for the omitted families). Note that Theorem 3.8 (`δ = 1, ε = -1`) has no
  such omission and holds unconditionally (`TimelikePosClassification.lean: thm38_timelike_pos_classification`).
- **Lean witness & repair**:
  - Spacelike (`SpacelikeClassification.lean`): counterexample `thm36_omitted_branches_counterexample`,
    explicit omitted models `spacelikeZeroBranchModel` and `spacelikeNegBranchModel`, and complete
    classification `spacelike_zmc_classification_twist_av`, `spacelike_zmc_classification_from_tmain`.
  - Timelike `(-1, 1)` (`TimelikeNegClassification.lean`): counterexample
    `thm39_omitted_branches_counterexample`, explicit omitted models `timelikeNegZeroBranchModel` and
    `timelikeNegTrigBranchModel`, and complete classification `thm39_timelike_neg_classification`,
    `thm39_timelike_neg_classification_from_tmain`.

### 6. Section 3.2.2 (lines 841 & 843): Dropped `e^{B u}` factor in the frame function `h(u)`

- **Paper statement**: Lines 841 and 843 write `h(u) = 2 A B / (1 - A² e^{2 B u})`.
- **Note**: From `h(u) = e^{2 a u} / ρ(u)` with `ρ(u) = (e^{2 a u} / (2 A B)) (e^{-B u} - A² e^{B u})`,
  the exact expression is `h(u) = 2 A B e^{B u} / (1 - A² e^{2 B u})`, which is required for the
  frame ODE `E₁' = h E₃, E₃' = h E₁` of lines 850–852.
- **Lean witness & repair**: `TimelikeNegClassification.lean`: `timelikeNegFrameH_ne_printed` and
  `timelikeNegFrame_ode`.

### 7. Remark 3.10 (Section 3.2.2, line 908): Squared conformal factor in first fundamental form

- **Paper statement**: For the second timelike Enneper surface (Eq. (35), `A = B = a = 1` in Theorem 3.9),
  line 908 prints `I = (1 / 16) e^{4 u} (e^{2 u} - 1)⁴ (-du² + dv²)`.
- **Note**: Direct differentiation of Eq. (35) (lines 901–905) yields
  `I = (1 / 4) e^{2 u} (e^{2 u} - 1)² (-du² + dv²)`; line 908 squares the conformal factor `ρ(u)²` a
  second time.
- **Lean witness & repair**: `TimelikeNegClassification.lean: remark310_secondTimelikeEnneper`.

### 8. Theorem 3.11 proof details (Section 3.3, lines 938, 948, 968)

- **Paper statement**: In the proof of Theorem 3.11, line 938 writes that
  the untwisted spacelike parametrization is defined for `u ≠ 0`, and lines 948 and 968 write `Ψ_θ(X(u, v)) = X(u, v + θ)`
  for the standard elliptic/hyperbolic rotations `Ψ_θ`. Additionally, the proof treats only the
  `C > 0` spacelike elliptic catenoid and the `(1, -1)` timelike catenoid.
- **Note**: The degeneracy locus of that parametrization is `u = -(\log A)/B` (which differs
  from `0` when `A ≠ 1`), and because the parameter enters as `B v`, `Ψ_θ` shifts `v` by `θ / B`
  rather than `θ` when `B ≠ 1` (i.e. `Ψ_{B θ}(X(u, v)) = X(u, v + θ)`). Nevertheless, Theorem 3.11
  itself holds unconditionally across all seven geometric ZMC catenoid families (elliptic,
  parabolic, and hyperbolic axes in both spacelike and timelike cases).
- **Lean witness & repair**: `UntwistedClassification.lean`:
  - Proof-detail witnesses: `untwistedEllipticCatenoid_degeneracy_locus_witness`,
    `untwistedCatenoid_rotation_speed_witness`.
  - Unconditional theorem across all seven families: `theorem_untwisted_zmc_associate_of_revolution`.

### 9. Section 4.1 (lines 985–1019): Spacelike Weierstrass representation & `ℰ_s(n, m)` examples

- **Missing factor `2` in Eq. (36) (line 986)**: Equation (36) writes
  `X(u, v) = Re ∫ Φ dz` for `Φ = ((1 + g²) ω / 2, i (1 - g²) ω / 2, g ω)`, whereas line 980 and the
  Björling formula Eq. (30) (line 989) use `X(z) = 2 Re ∫ Φ dz`; thus Eq. (36) equals half
  the Björling parametrization (`SpacelikeExamples.lean: wr_factor_two_discrepancy`,
  `thm33_weierstrass_match`).
- **Sign in `φ₂ dz` (line 1004)**: Line 1004 prints
  `φ₂ dz = (i / 2) (z^{-(n + m + 1)} + z^{-(-n + m + 1)}) dz`, which has `+` instead of `-` for
  `(i / 2) (1 - g²) ω` (`SpacelikeExamples.lean: erratum_line1004_phi2_sign`,
  `enneperSpacelikePhi_laurent`).
- **Trivial index `(n, m) = (0, 0)` (line 1005)**: Line 1005 states that real periods appear in
  `φ₂ dz` when `n + m = 0` or `n - m = 0`, whereas at `(n, m) = (0, 0)` the two residues cancel and
  the real period vanishes identically (`SpacelikeExamples.lean: enneperSpacelikePhi_realPeriod_zero_zero`;
  sharp equivalence for `(n, m) ≠ (0, 0)` in `enneperSpacelikePhi_realPeriod_ne_zero_iff`).
- **Example `ℰ_s(2, -1)` (line 1012)**: Stated as corresponding to `n + m = 0`, whereas
  `2 + (-1) = 1 ≠ 0` and the surface has zero real period (`SpacelikeExamples.lean: example_Es_two_neg_one`).
- **Example `ℰ_s(2, 2)` (line 1017)**: Prints `g(z) = z` instead of `g(z) = z²` and describes the
  period as along the `x₁`-axis instead of the `x₂`-axis (`SpacelikeExamples.lean: example_Es_two_two`).
- **Example `ℰ_s(1, -1)` (line 1018)**: Claims `φ₁ dz` has real periods, whereas `Re ∮ φ₁ dz = 0`
  and the nonzero real period lies in `φ₂ dz`, with `Re ∮ φ₂ dz = -π` (so `2 Re ∮ φ₂ dz = -2 π ≠ 0`;
  `SpacelikeExamples.lean: example_Es_one_neg_one`).

### 10. Section 4.2 (lines 1041–1077): Timelike Weierstrass representation & `ℰ_t(n, m)` examples

- **Sign of `φ₃` in Weierstrass–Björling match (lines 1041–1045)**: With the Weierstrass data
  `(g, ω)` of lines 1041–1043 (`φ₂ - τ φ₃ = ω` vs. line 1043 giving `φ₂ + τ φ₃ = ω`, verified in
  `WeierstrassTimelike.lean: timelikeWeierstrassPhi_add_omega`), matching the Björling integrand
  from Section 3.2.1 (`thm38BjorlingPhi`) requires negating the third coordinate `φ₃`
  (`TimelikeExamples.lean: thm38_weierstrass_match`).
- **Swapped indices in `ℰ_t(2, 1)` vs. `ℰ_t(1, 2)` (lines 1056–1064)**: Item 1 (line 1056) is
  labeled `ℰ_t(2, 1)`, whereas the explicit parametrization printed at lines 1060–1064 is in fact
  `ℰ_t(1, 2)` (`TimelikeExamples.lean: example_Et_two_one`).
- **Swapped indices in `ℰ_t(1, -1)` vs. `ℰ_t(1, 1)` and residue claim for `ℰ_t(1, 1)` (lines 1065–1076)**:
  Item 2 (line 1065) is labeled `ℰ_t(1, -1)`, whereas the `φ₃ dz` formula at line 1066 and the
  explicit parametrization printed at lines 1068–1072 are in fact `ℰ_t(1, 1)`
  (`TimelikeExamples.lean: example_Et_one_neg_one`). In Item 3 (line 1073), the paper asserts that
  `φ₁ dz` of `ℰ_t(1, 1)` has real periods, whereas `Res_0(φ₁) = 0` and only `φ₂` and `φ₃` have
  nonzero residues, with `Im(Res_0(φ₃)) = 1/2` (`TimelikeExamples.lean: example_Et_one_one`).

## Source & Attribution

- **Title**: *On intrinsic rotational surfaces in the Lorentz-Minkowski space*
- **Author(s)**: Seher Kaya, Rafael López
- **Copyright**: Copyright © 2024 Seher Kaya, Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19499 (`arXiv:2411.19499v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s, zero external axiomatic postulates.
- **Namespace**: All declarations live in `namespace Papers.arxiv_2411_19499` and are exported via `Papers/arxiv_2411_19499.lean`.
- **Canonical carriers**: Built directly on `PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface` (`firstFundForm`, `secondFundForm`, `shapeOp`, `meanCurv`, `gaussCurv`, `IsNonDegenerateAt`, `IsUnitNormalAt`, `IsMinimalHypersurfaceOn`), `PaperLib.Geometry.PseudoRiemannian.LorentzFrenet` (`signedInner`, `signedCross3`), `PaperLib.Algebra.QuadraticAlgebra.SplitComplex` (`SplitComplex ℝ`), and `TauCeti.Analysis.Complex` (`Wirtinger`, `Laurent`, `Meromorphic.Order`).
- **Scope note**: Every mathematical definition, lemma, proposition, theorem, corollary, remark, and worked example in the compiled TeX (`smyth-surfaces-finalversion.tex`) is formalized, including complete sharp classifications and machine-checked counterexamples for formalization notes documented in `## Formalization Notes`. Visualization figures (graphics of the rendered surfaces in Section 4) are outside the theorem scope.

## Module Map

| Module | Content |
|:--- |:--- |
| `Basic.lean` | Minkowski 3-space `E₁³` metric & cross product, `IsOpenInterval`, `rectDomain`, `IsIntrinsicRotationalOn` (Def. 1.1), `HasTwistOn` (Def. 1.3), and automatic regularity/curvature API |
| `SurfacesOfRevolution.lean` | Proposition 1.2 for timelike, spacelike (`cosh` and `sinh`), and lightlike axes of revolution |
| `Enneper.lean` | Section 1 spacelike and timelike Enneper surfaces as intrinsic rotational ZMC surfaces with twist `α(v) = v` |
| `MainTheorem.lean` | Section 2 orthonormal moving frame, Levi-Civita connection (Lemma 2.1), Gauss equation (Lemma 2.2), Codazzi equations (Lemma 2.3), and shape-operator symmetry |
| `TwistTheorem.lean` | `HasNoOpenUmbilicSet`, Theorem 1.4 (`main_twist_cmc_and_linear`), Corollary 2.5 (`corollary_principalCurv_and_conformalODE`), and Theorem 2.7 (crossed-twist analysis and flat isoparametric generalized cylinders) |
| `MovingFrameCongruence.lean` | Lorentzian orthogonal group `O(2, 1)`, rigid-motion and homothety invariance, and moving-frame congruence (`intrinsicRotational_congruence`, `hasTwistOn_congruence`) |
| `ConformalFactorODE.lean` | Complete solution classification of Eq. (24) (Lemma 3.4) for both `ε = -1` and `ε = 1`, including the omitted `ε = 1` families |
| `SpacelikeAssociate.lean` | Harmonicity of conformal spacelike ZMC immersions, rectangle harmonic-conjugate existence, Proposition 3.1 (`associateSpacelike_hasTwistOn`), and `α(v) = a v` reduction (`exists_associateSpacelike_zero_shift`) |
| `TimelikeAssociate.lean` | Paracomplex calculus (`SplitComplex ℝ`), wave equation for paraconformal timelike ZMC immersions (Proposition 3.2), rectangle paraconjugate existence, Proposition 3.3 (`associateTimelike_hasTwistOn`), and `α(v) = a v` reduction |
| `SpacelikeClassification.lean` | Section 3.1 moving frame, Lemma 3.5, Theorem 3.6 (all 3 `C > 0` families + Enneper match), explicit `C = 0` and `C < 0` spacelike ZMC models, complete spacelike classification, and Theorem 3.6 counterexample |
| `TimelikePosClassification.lean` | Section 3.2.1 moving frame (`δ = 1, ε = -1`), Lemma 3.7, and unconditional Theorem 3.8 classification + Enneper match |
| `TimelikeNegClassification.lean` | Section 3.2.2 moving frame (`δ = -1, ε = 1`), Theorem 3.9, Remark 3.10 (second timelike Enneper surface), explicit `C = 0` and `C < 0` timelike `(-1, 1)` ZMC models, complete classification, and Theorem 3.9 counterexample |
| `UntwistedClassification.lean` | Section 3.3 one-parameter rotation subgroups (`ellipticRot3`, `hyperbolicRot1`, `parabolicRotNull`), `IsSurfaceOfRevolutionOn`, all seven ZMC catenoid models, and unconditional Theorem 3.11 |
| `WeierstrassSpacelike.lean` | Section 4.1 complex Weierstrass representation, stereographic normal, and Hopf-differential twist theorem (`spacelikeWeierstrassMap_hasTwistOn`) |
| `WeierstrassTimelike.lean` | Section 4.2 split-complex Weierstrass representation, paracomplex stereographic normal, and twist theorem (`timelikeWeierstrass_hasTwistOn_const`) |
| `SpacelikeExamples.lean` | Section 4.1 Björling-to-Weierstrass match, generalized spacelike Enneper family `ℰ_s(n, m)`, real periods, end orders, and worked examples `ℰ_s(1,2)`, `ℰ_s(1,0)`, `ℰ_s(2,-1)`, `ℰ_s(2,2)`, `ℰ_s(1,-1)` |
| `TimelikeExamples.lean` | Section 4.2 Björling-to-Weierstrass match, generalized timelike Enneper family `ℰ_t(n, m)`, split-complex Laurent residues, Remark 3.10 Weierstrass match, and worked examples `ℰ_t(1,2)`, `ℰ_t(1,0)`, `ℰ_t(2,1)`, `ℰ_t(1,-1)`, `ℰ_t(1,1)` |

## Paper-to-Lean Correspondence

| Source Location (`arXiv:2411.19499v1`) | Lean Declaration(s) (`Papers.arxiv_2411_19499`) |
|:--- |:--- |
| Section 1, Definition 1.1 | `IsIntrinsicRotationalOn` (`Basic.lean`) |
| Section 1, Proposition 1.2 | `revTimelikeAxis_intrinsicRotational`, `revSpacelikeAxisCosh_intrinsicRotational`, `revSpacelikeAxisSinh_intrinsicRotational`, `revLightlikeAxis_intrinsicRotational` (`SurfacesOfRevolution.lean`) |
| Section 1, Spacelike & Timelike Enneper surfaces | `spacelikeEnneper_hasTwistOn_Ioi`, `spacelikeEnneper_hasTwistOn_Iio`, `spacelikeEnneper_meanCurv_eq_zero`, `timelikeEnneper_hasTwistOn`, `timelikeEnneper_meanCurv_eq_zero` (`Enneper.lean`) |
| Section 1, Definition 1.3 | `HasTwistOn` (`Basic.lean`) |
| Section 1 & 2, Theorem 1.4 | `main_twist_cmc_and_linear`, `main_twist_cmc_and_linear_of_exists_ne_zero` (`TwistTheorem.lean`) |
| Section 2, Lemma 2.1 | `covDerivU_unitFrameU`, `covDerivU_unitFrameV`, `covDerivV_unitFrameU`, `covDerivV_unitFrameV` (`MainTheorem.lean`) |
| Section 2, Lemma 2.2 (Eq. (12)) | `intrinsic_curvature_UVV`, `intrinsicRotational_det_shapeOp`, `intrinsicRotational_gaussCurv`, `HasTwistOn.gauss_eq` (`MainTheorem.lean`) |
| Section 2, Lemma 2.3 (Eqs. (13)–(14)) | `intrinsicRotational_satisfiesCodazziCoord`, `HasTwistOn.codazzi_spacelike`, `HasTwistOn.codazzi_timelike` (`MainTheorem.lean`) |
| Section 2, Corollary 2.5 (Eqs. (17)–(18)) | `corollary_principalCurv_and_conformalODE`, `corollary_principalCurv_and_conformalODE_of_cmc_linear` (`TwistTheorem.lean`) |
| Section 2, Theorem 2.7 (Eqs. (19)–(20)) | `crossedTwist_timelike_impossible`, `crossedTwist_spacelike_impossible`, `crossedTwist_codazziGauss_timelike`, `crossedTwist_codazziGauss_spacelike`, `exists_crossedTwist_codazziGauss_solution`, `isoparametric_flat_is_generalizedCylinder` (`TwistTheorem.lean`) |
| Section 3, Proposition 3.1 (Eq. (21)) | `associateSpacelike_hasTwistOn`, `exists_associateSpacelike_hasTwistOn_shift`, `exists_associateSpacelike_zero_shift` (`SpacelikeAssociate.lean`) |
| Section 3, Proposition 3.2 | `associateTimelike_tangentSpan_eq`, `associateTimelike_firstFundForm`, `associateTimelike_meanCurv_eq_zero`, `associateTimelike_isUnitNormalAt`, `wave_of_paraconformal_timelike_zmc`, `isParaholomorphicAt_paracomplexDeriv_iff_zmc` (`TimelikeAssociate.lean`) |
| Section 3, Proposition 3.3 (Eq. (22)) | `associateTimelike_hasTwistOn`, `exists_associateTimelike_hasTwistOn_shift`, `exists_associateTimelike_zero_shift` (`TimelikeAssociate.lean`) |
| Section 3, Lemma 3.4 (Eqs. (24)–(25)) | `paperConformalFactor_isSol`, `IsOpenInterval.conformalFactorODE_neg_classification`, `IsOpenInterval.conformalFactorODE_pos_classification`, `conformalFactorODE_pos_omitted_solutions` (`ConformalFactorODE.lean`) |
| Section 3.1, Lemma 3.5 | `spacelikeFrame_orthonormal`, `spacelikeFrame_ode`, `lemma35_spacelikeBaseCurve_deriv` (`SpacelikeClassification.lean`) |
| Section 3.1, Theorem 3.6 | `thm36Case1_properties`, `thm36Case2_properties`, `thm36Case3_properties`, `thm36Case1_enneper_match`, `spacelike_zmc_classification_twist_av`, `spacelike_zmc_classification_from_tmain` (`SpacelikeClassification.lean`) |
| Section 3.2.1, Lemma 3.7 | `timelikePosFrame_orthonormal`, `timelikePosFrame_ode`, `lemma37_timelikePosBaseCurve_deriv` (`TimelikePosClassification.lean`) |
| Section 3.2.1, Theorem 3.8 | `thm38Case1_properties`, `thm38Case2_properties`, `thm38Case3_properties`, `thm38Case1_enneper_match`, `thm38_timelike_pos_classification`, `thm38_timelike_pos_classification_from_tmain` (`TimelikePosClassification.lean`) |
| Section 3.2.2, Theorem 3.9 | `timelikeNegFrame_ode`, `timelikeNegBaseCurve_deriv`, `thm39Case1_properties`, `thm39Case2_properties`, `thm39Case3_properties`, `thm39_timelike_neg_classification`, `thm39_timelike_neg_classification_from_tmain` (`TimelikeNegClassification.lean`) |
| Section 3.2.2, Remark 3.10 (and Eq. (35)) | `remark310_secondTimelikeEnneper` (`TimelikeNegClassification.lean`), `secondTimelikeEnneperWeierstrass_match` (`TimelikeExamples.lean`) |
| Section 3.3, Theorem 3.11 | `theorem_untwisted_spacelike_zmc_associate_of_revolution`, `theorem_untwisted_timelike_zmc_associate_of_revolution`, `theorem_untwisted_zmc_associate_of_revolution` (`UntwistedClassification.lean`) |
| Section 4.1, Spacelike Weierstrass & `ℰ_s(n, m)` | `spacelikeWeierstrassMap_hasTwistOn` (`WeierstrassSpacelike.lean`), `thm33_weierstrass_match`, `enneperSpacelikePhi_realPeriod`, `enneperSpacelikePhi_realPeriod_ne_zero_iff`, `enneperSpacelike_one_two_eq_spacelikeEnneper`, `enneperSpacelike_one_zero_eq_ellipticCatenoid`, `meromorphicOrderAt_es_ends`, `example_Es_two_neg_one`, `example_Es_two_two`, `example_Es_one_neg_one` (`SpacelikeExamples.lean`) |
| Section 4.2, Timelike Weierstrass & `ℰ_t(n, m)` | `timelikeWeierstrass_hasTwistOn_const` (`WeierstrassTimelike.lean`), `thm38_weierstrass_match`, `enneperTimelikeParam_firstFundForm_and_isMinimal`, `enneperTimelike_residue`, `enneperTimelike_one_two_eq_timelikeEnneper`, `enneperTimelike_one_zero_eq_timelikeCatenoid`, `example_Et_two_one`, `example_Et_one_neg_one`, `example_Et_one_one` (`TimelikeExamples.lean`) |
