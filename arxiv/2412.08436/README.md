# Formalization of `arXiv:2412.08436`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Piotr Pokora, *"On Poincaré polynomials for plane curves with
quasi-homogeneous singularities"*.

## Source & Attribution

- **Title**: *On Poincaré polynomials for plane curves with quasi‐homogeneous singularities*
- **Author(s)**: Piotr Pokora
- **Copyright**: Copyright © 2025 Piotr Pokora (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08436 (`arXiv:2412.08436`); DOI: https://doi.org/10.1112/blms.70112 (*Bulletin of the London Mathematical Society*, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable definitions, propositions, theorems, remarks, and concrete Section 3 arrangements
from `source.tex` (`arXiv:2412.08436`, published in *Bull. London
Math. Soc.* 2025, DOI `10.1112/blms.70112`) are formalized inside `namespace Papers.arxiv_2412_08436`
on canonical projective plane curves (`Projectivization ℂ (Fin 3 → ℂ)`), ternary homogeneous forms
(`MvPolynomial (Fin 3) ℂ`), convergent local analytic germs
(`TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)`), and rational polynomials (`Polynomial ℚ`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with exact scope noted
below.

- **Theorem 2.5 (`source.tex`, lines 188–196)**: Stated in the source as
  `(d - 1)^2 - d₁(d - d₁ - 1) = τ(C) ↔ C is free` without explicitly fixing `d₁ = mdr(f)` in the
  hypothesis. The formalization proves the sharp criterion fixing `d₁ = mdr(f)`
  (`duPlessisWall_theorem`, `duPlessisWall_mdr_theorem`) together with a concrete `7`-line
  counterexample (`dddpCounterexample_duPlessisWall_eq_for_three`) documented in
  `## Formalization Notes` below.
- **Conjecture 1.1 (`NumericalTeraosConjecture`)**: Formalized as an explicit `Prop` predicate
  rather than assumed. Passing discussion in Section 1 (`source.tex`, lines 89–90) notes that
  Marchesi–Vallès (`[Mar]`) gives counterexamples for triangular line arrangements.
- **Remark 3.5 (`bettiPoly`)**: Defines the complement Betti polynomial
  $B_M(t)$ directly via the formula recalled from `[Cog, Section 2.1]` and `[ST, Section 1.2]`
  (`source.tex`, lines 278–279) and proves $\mathfrak{P}(\mathcal{CL}; t) = B_M(t) + kt(t+1)$ and
  $B_M(-1) = \mathfrak{P}(\mathcal{CL}; -1)$, without constructing topological singular cohomology
  groups $H^i(M; \mathbb{Q})$.
- **Passing literature characterizations in Examples 3, 4, and 5**: Passing remarks citing external
  papers for *plus-one generated* (`[ABE]`, Example 3, line 274) and *nearly-free* (`[Malara]`,
  Example 4, line 320) properties (neither defined in `source.tex`) and projective-equivalence
  uniqueness (`[PP2023, Remark 2.5]`, Example 5, line 323) are outside the scope of `source.tex`;
  all non-freeness/freeness, singularity counts, and Poincaré polynomial splitting claims in
  Examples 1–5 are proved under standard Lean axioms.

## Formalization Notes

### Theorem 2.5: Missing `d₁ = mdr(f)` Hypothesis

- **Compiled source location**: `source.tex`, lines 188–196
  (Section 2, `arXiv:2412.08436v5`, Bull. London Math. Soc. 2025, DOI
  `10.1112/blms.70112`).
- **Discrepancy**: Theorem 2.5 is stated in the paper as:
  > Let $C : f = 0$ be a reduced curve in $\mathbb{P}^2_{\mathbb{C}}$. One has
  > $$(d - 1)^2 - d_1(d - d_1 - 1) = \tau(C)$$
  > if and only if $C : f = 0$ is a free curve, and then $\mathrm{mdr}(f) = d_1 \le (d - 1)/2$.

  Read literally with $d_1$ unfixed on the left-hand side (even restricting to $2d_1 \le d - 1$),
  the reverse implication does not hold: an integer $d_1 \le (d - 1)/2$ can satisfy
  $(d - 1)^2 - d_1(d - 1 - d_1) = \tau(C)$ for a non-free curve whenever $\mathrm{mdr}(f) \neq d_1$.
  Both du Plessis and Wall (`Math. Proc. Camb. Philos. Soc.` 126(2): 259–266, 1999, Theorem 3.2)
  and Section 3 of the paper itself (line 212, *"where $d_1 = \mathrm{mdr}(f)$"*) supply
  $d_1 = \mathrm{mdr}(f)$ as an explicit hypothesis.
- **Lean counterexample on genuine carriers** (`Papers/arxiv-2412.08436/ExamplesLine.lean`):
  Consider the reduced $7$-line arrangement
  $$C : x(x - z)y(y - z)(y - 2z)(y - 3z)(y - 4z) = 0$$
  (`dddpCounterexampleC`, `dddpCounterexample_isLineArrangement`) of degree $d = 7$, which has $11$
  ordinary double points and $1$ ordinary quintuple point, hence total Tjurina number
  $\tau(C) = 11 \cdot 1^2 + 1 \cdot 4^2 = 27$ (`dddpCounterexample_totalTjurinaNumber`). For
  $d_1 = 3$ (which satisfies $2 d_1 = 6 \le d - 1$),
  $$(7 - 1)^2 - 3(7 - 1 - 3) = 36 - 9 = 27 = \tau(C),$$
  yet `(-5x^2 + 6xz, 2xy - yz, 2xz - z^2)` is a nontrivial degree-$2$ Jacobian syzygy
  (`dddpCounterexample_mdr_le`, so $\mathrm{mdr}(f) \le 2 < 3$), and $C$ is not free
  (`dddpCounterexample_not_free`), packaged in `dddpCounterexample_duPlessisWall_eq_for_three`.
- **Sharp formalized statements** (`Papers/arxiv-2412.08436/Basic.lean`):
  `duPlessisWall_theorem` substitutes `mdr f` directly
  (`((d - 1) ^ 2 - mdr f * (d - 1 - mdr f) = totalTjurinaNumber f ↔ IsFreePlaneCurve d f) ∧ (IsFreePlaneCurve d f → 2 * mdr f ≤ d - 1)`),
  and `duPlessisWall_mdr_theorem` takes `(hd₁ : d₁ = mdr f)` as an explicit hypothesis to prove
  `(d - 1) ^ 2 - d₁ * (d - 1 - d₁) = totalTjurinaNumber f ↔ IsFreePlaneCurve d f ∧ mdr f = d₁ ∧ 2 * d₁ ≤ d - 1`.

## Module & Section Correspondence

| Source section / result (`source.tex`) | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 1, weak combinatorics (lines 83–85) | `Basic.lean` | `IsSmoothPlaneCurve`, `IsCurveArrangement`, `degCount`, `singCount`, `SameWeakCombinatorics` |
| Conjecture 1.1 (lines 86–88) | `Basic.lean` | `NumericalTeraosConjecture` |
| Definition 1.2 (lines 90–93) | `Basic.lean` | `reducedPoincarePoly` |
| Theorem 1.3 (lines 95–99) | `MainTheorems.lean` | `lineArrangement_terao_factorization` |
| Definition 1.4 & invariance (lines 101–107) | `Basic.lean`, `MainTheorems.lean` | `combinatorialPoincarePoly`, `combinatorialPoincarePoly_eq_of_sameWeakCombinatorics`, `reducedPoincarePoly_eq_combinatorialPoincarePoly` |
| Theorem 1.5 (lines 111–116) | `MainTheorems.lean` | `conicLine_combinatorialPoincarePoly_eq`, `conicLine_combinatorialPoincarePoly_splits`, `_eq_of_mult_le_four` |
| Theorem 1.6 (lines 121–126) | `MainTheorems.lean` | `conicArrangement_aSing_poincare_eq`, `conicArrangement_aSing_poincare_splits` |
| Definition 1.7 ($d$-arrangement, lines 129–135) | `MainTheorems.lean` | `IsDArrangement` |
| Theorem 1.8 (lines 137–143) | `MainTheorems.lean` | `dArrangement_free_ineq` |
| Section 2 invariants & Theorem 2.5 (lines 151–196) | `Basic.lean`, `GlobalInvariants.lean`, `DuPlessisWall.lean`, `JacobianSyzygy.lean` | `totalTjurinaNumber_eq_sum_ord`, `duPlessisWall_theorem`, `duPlessisWall_mdr_theorem`, `duPlessisWall_isFreePlaneCurve_iff`, `IsFreePlaneCurve`, `mdr`, `jacobianDegree` |
| Section 2–3 local analytic & formal singularity machinery (lines 151–172, 289–326) | `OrdinarySingularity.lean`, `LocalIntersection.lean`, `AnalyticGerm.lean`, `QuasiHomogeneous.lean` | `IsOrdinarySingularity`, `interMult`, `IsAnalyticASingularity`, `IsQuasiHomogeneous`, `IsQuasiHomogeneous.analyticTjurinaNumber_eq_analyticMilnorNumber` |
| Proposition 3.1 (lines 199–234) | `MainTheorems.lean` | `conicLine_sum_poincare_coeff` |
| Example 1 / 3.2 (lines 247–257) | `ExamplesEx1.lean` | `ex1C`, `ex1_isConicLineArrangement`, `ex1_weakCombinatorics`, `ex1_combinatorialPoincarePoly`, `ex1_not_splits`, `ex1_not_free` |
| Example 2 / 3.3 (lines 258–268) | `ExamplesEx2.lean` | `ex2C`, `ex2_isConicLineArrangement`, `ex2_weakCombinatorics`, `ex2_totalTjurinaNumber`, `ex2_isFreePlaneCurve`, `ex2_combinatorialPoincarePoly`, `ex2_combinatorialPoincarePoly_splits` |
| Example 3 / 3.4 (lines 269–275) | `ExamplesLine.lean` | `ex3C`, `ex3_isLineArrangement`, `ex3_weakCombinatorics`, `ex3_reducedPoincarePoly`, `ex3_not_splits`, `ex3_not_free` |
| Theorem 2.5 counterexample (lines 188–196) | `ExamplesLine.lean` | `dddpCounterexampleC`, `dddpCounterexample_duPlessisWall_eq_for_three` |
| Remark 3.5 (lines 276–288) | `MainTheorems.lean` | `bettiPoly`, `combinatorialPoincarePoly_eq_bettiPoly_add`, `combinatorialPoincarePoly_eval_neg_one` |
| Definition 3.6 & Proposition 3.7 (lines 290–313) | `MainTheorems.lean` | `HasOnlyConicASingularities`, `conicArrangementPoincarePoly`, `conicArrangement_aSing_coeff_eq` |
| Example 4 / 3.8 (lines 315–321) | `ExamplesEx4.lean` | `ex4C`, `ex4_isTwoArrangement`, `ex4_hasOnlyConicASingularities`, `ex4_counts`, `ex4_poincarePoly`, `ex4_not_splits`, `ex4_not_free` |
| Example 5 / 3.9 (lines 322–326) | `ExamplesEx5.lean` | `ex5C`, `ex5_isTwoArrangement`, `ex5_hasOnlyConicASingularities`, `ex5_counts`, `ex5_isFreePlaneCurve`, `ex5_poincarePoly`, `ex5_poincarePoly_eq_mul`, `ex5_poincarePoly_splits` |
| Remark 3.10 (general $\mathfrak{P}(C; t)$, lines 327–333) | `Basic.lean` | `curvePoincarePoly`, `curvePoincarePoly_eq_mul_of_isFreePlaneCurve`, `curvePoincarePoly_splits_of_isFreePlaneCurve` |
| Remark 3.11 ($2$-arrangement inequality, lines 358–361) | `MainTheorems.lean` | `twoArrangement_free_ineq`, `not_exists_free_twoArrangement_of_mult_le_four` |
| Supporting chart & local singularity criteria | `ProjectiveCharts.lean` | `affPt`, `infYPt`, `infDiagPt`, `isOrdinarySingularityAt_arrangementPoly_of_chartPoly`, `isASingularityAt_of_pullback_unit_mul_branches`, `isFreePlaneCurve_and_mdr_of_crossProduct_eq` |
