module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Jana, "Characterization and
   dynamics of certain classes of polynomial vector fields on the torus", arXiv:2401.07843,
   https://arxiv.org/abs/2401.07843, DOI: https://doi.org/10.1016/j.jmaa.2024.128875. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.DarbouxIntegrability.Algebraic
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.CompactFlows
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.FirstIntegrals
public import Papers.arxiv_2401_07843.Defs
public import Papers.arxiv_2401_07843.TorusCharts

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2401_07843.Classification
import Papers.arxiv_2401_07843.PseudoType

/-!
# Singularities and Planar Pushforward Classification on $\mathbb{T}^2_a$

Singular loci of quadratic, degree-one, and axial rotational polynomial vector fields on
$\mathbb{T}^2_a \subset \mathbb{R}^3$, smooth upper/lower half-torus chart diffeomorphisms and
tangent pushforward compatibility, and local planar equilibrium classification (generalized,
literal, semicircle intermediate-value refinement, and concrete witnesses) for Supriyo Jana,
*"Characterization and dynamics of certain classes of polynomial vector fields on the torus"*
(`arXiv:2401.07843`, `manuscript_rev2.tex`).

## Main declarations

* `not_isSingularPt_of_quadratic_chi_two_ne_zero`,
  `singularSet_inter_torusSet_eq_empty_of_quadratic`, `singularSet_inter_torusSet_axialRotational`,
  `singularSet_inter_torusSet_eq_empty_of_vecFieldDegree_eq_one`,
  `isIsolatedSingularPtOn_axialRotational_iff`: singular loci on `torusSet a`.
* `bijOn_projXY_upperHalfTorus`, `bijOn_projXY_lowerHalfTorus`, `contDiff_projXY`,
  `contDiffOn_liftUpper`, `contDiffOn_liftLower`, `fderiv_liftUpper_pushforwardUpper`,
  `fderiv_liftLower_pushforwardLower`: smooth half-torus charts and tangent pushforwards.
* `planarJacobianMatrix_pushforwardUpper_axialRotational`,
  `pushforwardUpper_singularPt_classification`, `pushforwardLower_singularPt_classification`,
  `pushforwardUpper_isolatedSingularPt_trichotomy`: planar Jacobian and degenerate trichotomy.
* `fderiv_eq_zero_of_isolated_zero`, `witness_semiHyperbolic_upperHalfTorus`,
  `witness_nilpotent_upperHalfTorus`, `witness_isolated_linearlyZero_upperHalfTorus`: semicircle
  IVT refinement and concrete equilibrium witnesses.

## Source correspondence

Corresponds to `manuscript_rev2.tex` (`arXiv:2401.07843`,
Sections 2 and 6): Theorem 2.7 (`\label{thm:quad-singular-pt}`, L219–221, L690–696),
Proposition 2.8 (`\label{prop:sing-pt}`, L223–225, L698–700), Remark 6.1 (L701–703), isolated
singularities on $\mathbb{T}^2$ (L705–706), half-torus charts and pushforwards (L710–715), and
Definition 6.2 and Proposition 6.3 (`\label{thm:ch-sing-pt}`, L716–754).

## Formalization Notes

None.

Developed under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2401_07843

open MvPolynomial
open PaperLib
open PaperLib.MvPolynomial PaperLib.Dynamics
open scoped Topology ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Poly3" => MvPolynomial (Fin 3) ℝ

/-! ### 1. Singular Loci on $\mathbb{T}^2_a$ for Quadratic, Axial Rotational, and Linear Fields -/

section SingularLoci

/-- A polynomial vector field `χ` of degree at most `2` tangent to `torusSet a` (`1 < a`) with
nonzero vertical component `χ 2 ≠ 0` has no singular point on `torusSet a`. -/
theorem not_isSingularPt_of_quadratic_chi_two_ne_zero {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → Poly3} (hχ : vecFieldDegree χ ≤ 2) (htorus : IsVecFieldOnTorus a χ)
    (hR : χ 2 ≠ 0) {p : ℝ³} (hp : p ∈ torusSet a) :
    ¬ IsSingularPt (realPolyVecField χ) p := by
  obtain ⟨α, f, _, hχ_eq, _⟩ := (isVecFieldOnTorus_quadratic_iff ha hχ).mp htorus
  have hα : α ≠ 0 := fun h0 ↦ hR (by
    rw [hχ_eq, quadTorusField_two, h0, zero_div, map_zero, zero_mul])
  intro hsing
  have hall := realPolyVecField_eq_zero_iff.mp (isSingularPt_iff.mp hsing)
  have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
  rw [hχ_eq, quadTorusField_zero] at h0; rw [hχ_eq, quadTorusField_one] at h1
  rw [hχ_eq, quadTorusField_two] at h2
  simp only [evalEuclidean_add, evalEuclidean_sub, evalEuclidean_mul, evalEuclidean_neg,
    evalEuclidean_pow, evalEuclidean_C, evalEuclidean_X] at h0 h1 h2
  have htor := mem_torusSet_iff.mp hp
  have hW : -(a ^ 2 * (p 0 ^ 2 + p 1 ^ 2)) + p 2 ^ 2 + (a ^ 4 - 1) = 0 :=
    (mul_eq_zero.mp h2).resolve_left (div_ne_zero hα two_ne_zero)
  have hrad_prod : (p 0 ^ 2 + p 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2 - a ^ 2) = 0 := by
    linear_combination htor - hW
  have hr_eq : p 0 ^ 2 + p 1 ^ 2 = a ^ 2 := sub_eq_zero.mp
    ((mul_eq_zero.mp hrad_prod).resolve_left (radSq_pos_of_mem_torusSet ha hp).ne')
  have hz_sq : p 2 ^ 2 = 1 := by nlinarith [htor, hr_eq]
  have hdot : α / 4 * (p 0 ^ 2 + p 1 ^ 2) * p 2 = 0 := by linear_combination p 0 * h0 + p 1 * h1
  rw [hr_eq] at hdot
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hα (by norm_num)) (by nlinarith))
    (fun hz0 ↦ by rw [hz0] at hz_sq; norm_num at hz_sq) hdot

/-- For `1 < a`, the singular set of any polynomial vector field `χ` of degree at most `2` on
`torusSet a` with `χ 2 ≠ 0` is disjoint from `torusSet a`. -/
theorem singularSet_inter_torusSet_eq_empty_of_quadratic {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → Poly3} (hχ : vecFieldDegree χ ≤ 2) (htorus : IsVecFieldOnTorus a χ)
    (hR : χ 2 ≠ 0) : singularPtSet (realPolyVecField χ) ∩ torusSet a = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hs, hp⟩ ↦
    not_isSingularPt_of_quadratic_chi_two_ne_zero ha hχ htorus hR hp
      (mem_singularPtSet_iff_isSingularPt.mp hs)

/-- On `torusSet a` (`1 < a`), a point `p` is a singular point of `![A * X 1, -A * X 0, 0]` if
and only if `evalEuclidean A p = 0`. -/
theorem isSingularPt_axialRotational_iff_of_mem_torusSet {a : ℝ} (ha : 1 < a) (A : Poly3)
    {p : ℝ³} (hp : p ∈ torusSet a) :
    IsSingularPt (realPolyVecField ![A * X 1, -A * X 0, 0]) p ↔ evalEuclidean A p = 0 := by
  rw [isSingularPt_iff, realPolyVecField_eq_zero_iff]
  refine ⟨fun hall ↦ ?_, fun hA i ↦ by fin_cases i <;> simp [hA]⟩
  have h0 : evalEuclidean A p * p 1 = 0 := by simpa using hall 0
  have h1 : -(evalEuclidean A p * p 0) = 0 := by simpa [neg_mul] using hall 1
  exact (xy_ne_zero_of_mem_torusSet ha hp).elim
    (fun hx0 ↦ (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right hx0)
    (fun hx1 ↦ (mul_eq_zero.mp h0).resolve_right hx1)

/-- For `1 < a` and any `A : MvPolynomial (Fin 3) ℝ`, the singular points of
`![A * X 1, -A * X 0, 0]` on `torusSet a` form `{p ∈ torusSet a | evalEuclidean A p = 0}`. -/
theorem singularSet_inter_torusSet_axialRotational {a : ℝ} (ha : 1 < a) (A : Poly3) :
    singularPtSet (realPolyVecField ![A * X 1, -A * X 0, 0]) ∩ torusSet a =
      {p ∈ torusSet a | evalEuclidean A p = 0} := by
  ext p; simp only [Set.mem_inter_iff, mem_singularPtSet_iff_isSingularPt, Set.mem_sep_iff]
  exact ⟨fun ⟨hs, hp⟩ ↦ ⟨hp, (isSingularPt_axialRotational_iff_of_mem_torusSet ha A hp).mp hs⟩,
    fun ⟨hp, hA⟩ ↦ ⟨(isSingularPt_axialRotational_iff_of_mem_torusSet ha A hp).mpr hA, hp⟩⟩

/-- For `1 < a`, the singular set of any degree-`1` polynomial vector field on `torusSet a` is
disjoint from `torusSet a`. -/
theorem singularSet_inter_torusSet_eq_empty_of_vecFieldDegree_eq_one {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → Poly3} (hχ : vecFieldDegree χ = 1) (htorus : IsVecFieldOnTorus a χ) :
    singularPtSet (realPolyVecField χ) ∩ torusSet a = ∅ := by
  obtain ⟨_, c, hc, rfl⟩ := isPseudoType_one_of_vecFieldDegree_eq_one ha hχ htorus
  rw [singularSet_inter_torusSet_axialRotational ha (C c)]
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h0⟩ ↦ hc (by simpa using h0)

/-- For `1 < a`, `q` is an isolated singular point of `![A * X 1, -A * X 0, 0]` on `torusSet a`
if and only if `q` is an isolated point of `{p ∈ torusSet a | evalEuclidean A p = 0}`. -/
theorem isIsolatedSingularPtOn_axialRotational_iff {a : ℝ} (ha : 1 < a) (A : Poly3) (q : ℝ³) :
    IsIsolatedSingularPtOn (realPolyVecField ![A * X 1, -A * X 0, 0]) (torusSet a) q ↔
      q ∈ {p ∈ torusSet a | evalEuclidean A p = 0} ∧
        ∃ U ∈ nhds q, ∀ p ∈ {p ∈ torusSet a | evalEuclidean A p = 0} ∩ U, p = q := by
  rw [isIsolatedSingularPtOn_iff]
  refine ⟨fun ⟨hq, hs, U, hU, hiso⟩ ↦ ⟨⟨hq,
      (isSingularPt_axialRotational_iff_of_mem_torusSet ha A hq).mp hs⟩, U, hU,
      fun p ⟨⟨hp, hAp⟩, hpU⟩ ↦ hiso p ⟨hp, hpU⟩
        ((isSingularPt_axialRotational_iff_of_mem_torusSet ha A hp).mpr hAp)⟩,
    fun ⟨⟨hq, hAq⟩, U, hU, hiso⟩ ↦ ⟨hq,
      (isSingularPt_axialRotational_iff_of_mem_torusSet ha A hq).mpr hAq, U, hU,
      fun p ⟨hp, hpU⟩ hsp ↦ hiso p ⟨⟨hp,
        (isSingularPt_axialRotational_iff_of_mem_torusSet ha A hp).mp hsp⟩, hpU⟩⟩⟩

end SingularLoci

/-! ### 2. Smooth Half-Torus Chart Diffeomorphisms and Tangent Pushforward Fidelity -/

section HalfTorusCharts

private abbrev proj2 (i : Fin 2) : ℝ² →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
private abbrev proj3 (i : Fin 3) : ℝ³ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
private noncomputable def projXYCLM : ℝ³ →L[ℝ] ℝ² :=
  (proj3 0).smulRight (EuclideanSpace.single 0 1) + (proj3 1).smulRight (EuclideanSpace.single 1 1)
private lemma projXY_eq_clm : (projXY : ℝ³ → ℝ²) = projXYCLM := by
  ext p i; fin_cases i <;> simp [projXYCLM, proj3]
private def torusRadicand (a : ℝ) (x : ℝ²) : ℝ := 1 - (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) ^ 2
private lemma torusRadicand_pos {a : ℝ} {x : ℝ²} (hx : x ∈ torusAnnulus a) :
    0 < torusRadicand a x := by
  rw [mem_torusAnnulus_iff] at hx; dsimp [torusRadicand]
  set u := x 0 ^ 2 + x 1 ^ 2 - a ^ 2; nlinarith [sq_nonneg (u + 1), sq_nonneg (u - 1)]
private lemma contDiff_torusRadicand (a : ℝ) : ContDiff ℝ ∞ (torusRadicand a) :=
  contDiff_const.sub ((((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2)).sub
    contDiff_const |>.pow 2)
private lemma hasFDerivAt_torusRadicand (a : ℝ) (x : ℝ²) :
    HasFDerivAt (torusRadicand a)
      ((-4 * (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) * x 0) • proj2 0 +
        (-4 * (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) * x 1) • proj2 1) x := by
  have h0 : HasFDerivAt (fun y : ℝ² ↦ y 0 ^ 2) ((2 * x 0) • proj2 0) x :=
    ((proj2 0).hasFDerivAt.pow 2).congr_fderiv (by ext w; simp [proj2])
  have h1 : HasFDerivAt (fun y : ℝ² ↦ y 1 ^ 2) ((2 * x 1) • proj2 1) x :=
    ((proj2 1).hasFDerivAt.pow 2).congr_fderiv (by ext w; simp [proj2])
  have hsq : HasFDerivAt (fun y : ℝ² ↦ (y 0 ^ 2 + y 1 ^ 2 - a ^ 2) ^ 2)
      ((2 * (x 0 ^ 2 + x 1 ^ 2 - a ^ 2)) • ((2 * x 0) • proj2 0 + (2 * x 1) • proj2 1)) x :=
    (((h0.add h1).sub_const (a ^ 2)).pow 2).congr_fderiv (by ext w; simp [proj2])
  exact ((hasFDerivAt_const (1 : ℝ) x).sub hsq).congr_fderiv (by ext w; simp [proj2]; ring)

private def halfTorus (sgn : Bool) (a : ℝ) : Set ℝ³ :=
  if sgn then upperHalfTorus a else lowerHalfTorus a
private noncomputable def liftChart (sgn : Bool) (a : ℝ) : ℝ² → ℝ³ :=
  if sgn then liftUpper a else liftLower a
private noncomputable def pushforwardChart (sgn : Bool) (a : ℝ) (χ : Fin 3 → Poly3) : ℝ² → ℝ² :=
  if sgn then pushforwardUpper a χ else pushforwardLower a χ
private def sgnReal (sgn : Bool) : ℝ := if sgn then 1 else -1
private lemma liftChart_eq_smul (sgn : Bool) (a : ℝ) :
    liftChart sgn a = fun x : ℝ² ↦
      x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 +
        (sgnReal sgn * Real.sqrt (torusRadicand a x)) • EuclideanSpace.single 2 1 := by
  cases sgn <;> { ext x i; fin_cases i <;> simp [liftChart, sgnReal, torusRadicand] }
private lemma liftChart_mem_halfTorus (sgn : Bool) {a : ℝ} {x : ℝ²} (hx : x ∈ torusAnnulus a) :
    liftChart sgn a x ∈ halfTorus sgn a := by
  cases sgn; exacts [liftLower_mem_lowerHalfTorus hx, liftUpper_mem_upperHalfTorus hx]
private lemma projXY_liftChart (sgn : Bool) (a : ℝ) (x : ℝ²) :
    projXY (liftChart sgn a x) = x := by cases sgn <;> simp [liftChart]
private lemma mem_halfTorus_iff_sgn (sgn : Bool) {a : ℝ} {q : ℝ³} :
    q ∈ halfTorus sgn a ↔ q ∈ torusSet a ∧ 0 < sgnReal sgn * q 2 := by
  cases sgn <;> simp [halfTorus, sgnReal]
private lemma projXY_mem_torusAnnulus_of_mem_halfTorus (sgn : Bool) {a : ℝ} {q : ℝ³}
    (hq : q ∈ halfTorus sgn a) : projXY q ∈ torusAnnulus a := by
  obtain ⟨htor, hqz⟩ := (mem_halfTorus_iff_sgn sgn).mp hq
  rw [mem_torusSet_iff] at htor; rw [mem_torusAnnulus_iff, projXY_zero, projXY_one]
  set u := q 0 ^ 2 + q 1 ^ 2 - a ^ 2
  have hqz_ne : q 2 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hqz; exact lt_irrefl 0 hqz
  have hu2 : u ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero hqz_ne]
  exact ⟨by nlinarith [sq_nonneg (u + 1)], by nlinarith [sq_nonneg (u - 1)]⟩
private lemma liftChart_projXY (sgn : Bool) {a : ℝ} {q : ℝ³} (hq : q ∈ halfTorus sgn a) :
    liftChart sgn a (projXY q) = q := by
  cases sgn
  · obtain ⟨htor, hqz⟩ := mem_lowerHalfTorus_iff.mp hq
    have hrad : 1 - (q 0 ^ 2 + q 1 ^ 2 - a ^ 2) ^ 2 = q 2 ^ 2 := by
      linear_combination -(mem_torusSet_iff.mp htor)
    dsimp [liftChart]; ext i; fin_cases i <;>
      simp only [Fin.reduceFinMk, Fin.isValue, liftLower_zero, liftLower_one, liftLower_two,
        projXY_zero, projXY_one]
    rw [hrad, Real.sqrt_sq_eq_abs, abs_of_neg hqz, neg_neg]
  · obtain ⟨htor, hqz⟩ := mem_upperHalfTorus_iff.mp hq
    have hrad : 1 - (q 0 ^ 2 + q 1 ^ 2 - a ^ 2) ^ 2 = q 2 ^ 2 := by
      linear_combination -(mem_torusSet_iff.mp htor)
    dsimp [liftChart]; ext i; fin_cases i <;>
      simp only [Fin.reduceFinMk, Fin.isValue, liftUpper_zero, liftUpper_one, liftUpper_two,
        projXY_zero, projXY_one]
    rw [hrad, Real.sqrt_sq hqz.le]

/-- Orthogonal projection `projXY` maps `upperHalfTorus a` into `torusAnnulus a`. -/
theorem projXY_mem_torusAnnulus_of_mem_upperHalfTorus {a : ℝ} {q : ℝ³}
    (hq : q ∈ upperHalfTorus a) : projXY q ∈ torusAnnulus a :=
  projXY_mem_torusAnnulus_of_mem_halfTorus true hq

/-- On `upperHalfTorus a`, `liftUpper a` is a left inverse to `projXY`. -/
@[simp] theorem liftUpper_projXY {a : ℝ} {q : ℝ³} (hq : q ∈ upperHalfTorus a) :
    liftUpper a (projXY q) = q := liftChart_projXY true hq

/-- `projXY` restricts to a bijection from `upperHalfTorus a` onto `torusAnnulus a`. -/
theorem bijOn_projXY_upperHalfTorus (a : ℝ) :
    Set.BijOn projXY (upperHalfTorus a) (torusAnnulus a) :=
  ⟨fun _ hq ↦ projXY_mem_torusAnnulus_of_mem_upperHalfTorus hq,
    fun _ hq₁ _ hq₂ heq ↦ by rw [← liftUpper_projXY hq₁, heq, liftUpper_projXY hq₂],
    fun x hx ↦ ⟨liftUpper a x, liftUpper_mem_upperHalfTorus hx, projXY_liftUpper a x⟩⟩

/-- Orthogonal projection `projXY` maps `lowerHalfTorus a` into `torusAnnulus a`. -/
theorem projXY_mem_torusAnnulus_of_mem_lowerHalfTorus {a : ℝ} {q : ℝ³}
    (hq : q ∈ lowerHalfTorus a) : projXY q ∈ torusAnnulus a :=
  projXY_mem_torusAnnulus_of_mem_halfTorus false hq

/-- On `lowerHalfTorus a`, `liftLower a` is a left inverse to `projXY`. -/
@[simp] theorem liftLower_projXY {a : ℝ} {q : ℝ³} (hq : q ∈ lowerHalfTorus a) :
    liftLower a (projXY q) = q := liftChart_projXY false hq

/-- `projXY` restricts to a bijection from `lowerHalfTorus a` onto `torusAnnulus a`. -/
theorem bijOn_projXY_lowerHalfTorus (a : ℝ) :
    Set.BijOn projXY (lowerHalfTorus a) (torusAnnulus a) :=
  ⟨fun _ hq ↦ projXY_mem_torusAnnulus_of_mem_lowerHalfTorus hq,
    fun _ hq₁ _ hq₂ heq ↦ by rw [← liftLower_projXY hq₁, heq, liftLower_projXY hq₂],
    fun x hx ↦ ⟨liftLower a x, liftLower_mem_lowerHalfTorus hx, projXY_liftLower a x⟩⟩

/-- Orthogonal projection `projXY` is `C^∞` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_projXY : ContDiff ℝ ∞ projXY := by rw [projXY_eq_clm]; exact projXYCLM.contDiff

private lemma contDiffAt_liftChart (sgn : Bool) {a : ℝ} {x : ℝ²} (hx : x ∈ torusAnnulus a) :
    ContDiffAt ℝ ∞ (liftChart sgn a) x := by
  rw [liftChart_eq_smul]
  have hz : ContDiffAt ℝ ∞ (fun y ↦ sgnReal sgn * Real.sqrt (torusRadicand a y)) x :=
    contDiffAt_const.mul ((Real.contDiffAt_sqrt (torusRadicand_pos hx).ne').comp x
      (contDiff_torusRadicand a).contDiffAt)
  exact (((proj2 0).contDiff.contDiffAt.smul contDiffAt_const).add
    ((proj2 1).contDiff.contDiffAt.smul contDiffAt_const)).add (hz.smul contDiffAt_const)

/-- `liftUpper a` is `C^∞` at every point `x ∈ torusAnnulus a`. -/
theorem contDiffAt_liftUpper {a : ℝ} {x : ℝ²} (hx : x ∈ torusAnnulus a) :
    ContDiffAt ℝ ∞ (liftUpper a) x := contDiffAt_liftChart true hx

/-- `liftUpper a` is `C^∞` on `torusAnnulus a`. -/
theorem contDiffOn_liftUpper (a : ℝ) : ContDiffOn ℝ ∞ (liftUpper a) (torusAnnulus a) :=
  fun _ hx ↦ (contDiffAt_liftUpper hx).contDiffWithinAt

/-- `liftLower a` is `C^∞` at every point `x ∈ torusAnnulus a`. -/
theorem contDiffAt_liftLower {a : ℝ} {x : ℝ²} (hx : x ∈ torusAnnulus a) :
    ContDiffAt ℝ ∞ (liftLower a) x := contDiffAt_liftChart false hx

/-- `liftLower a` is `C^∞` on `torusAnnulus a`. -/
theorem contDiffOn_liftLower (a : ℝ) : ContDiffOn ℝ ∞ (liftLower a) (torusAnnulus a) :=
  fun _ hx ↦ (contDiffAt_liftLower hx).contDiffWithinAt

private lemma hasFDerivAt_liftChart (sgn : Bool) {a : ℝ} {x : ℝ²} (hx : x ∈ torusAnnulus a) :
    let z := liftChart sgn a x 2
    HasFDerivAt (liftChart sgn a)
      ((proj2 0).smulRight (EuclideanSpace.single 0 1) +
        (proj2 1).smulRight (EuclideanSpace.single 1 1) +
        ((1 / (2 * z)) • ((-4 * (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) * x 0) • proj2 0 +
          (-4 * (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) * x 1) • proj2 1)).smulRight
          (EuclideanSpace.single 2 1)) x := by
  dsimp only; set z := liftChart sgn a x 2
  have hz_eq : z = sgnReal sgn * Real.sqrt (torusRadicand a x) := by
    cases sgn <;> simp [z, liftChart, sgnReal, torusRadicand]
  have hsgn_sq : sgnReal sgn * sgnReal sgn = 1 := by cases sgn <;> simp [sgnReal]
  have hz : HasFDerivAt (fun y : ℝ² ↦ sgnReal sgn * Real.sqrt (torusRadicand a y))
      ((1 / (2 * z)) • ((-4 * (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) * x 0) • proj2 0 +
        (-4 * (x 0 ^ 2 + x 1 ^ 2 - a ^ 2) * x 1) • proj2 1)) x := by
    have hs := ((Real.hasDerivAt_sqrt (torusRadicand_pos hx).ne').comp_hasFDerivAt x
      (hasFDerivAt_torusRadicand a x)).const_mul (sgnReal sgn)
    have hcoeff : sgnReal sgn * (1 / (2 * Real.sqrt (torusRadicand a x))) = 1 / (2 * z) := by
      have hsr := (Real.sqrt_pos.mpr (torusRadicand_pos hx)).ne'
      have hsgn_ne : sgnReal sgn ≠ 0 := by cases sgn <;> simp [sgnReal]
      rw [hz_eq]; field_simp [hsr, hsgn_ne]; linear_combination hsgn_sq
    exact hs.congr_fderiv (by rw [smul_smul, hcoeff])
  have hsmul := (((proj2 0).hasFDerivAt.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    ((proj2 1).hasFDerivAt.smul_const (EuclideanSpace.single 1 1))).add
    (hz.smul_const (EuclideanSpace.single 2 1))
  exact hsmul.congr_of_eventuallyEq (.of_forall fun y ↦ by rw [liftChart_eq_smul]; rfl)
private lemma fderiv_liftChart_pushforwardChart (sgn : Bool) {a : ℝ} {χ : Fin 3 → Poly3}
    (htorus : IsVecFieldOnTorus a χ) {x : ℝ²} (hx : x ∈ torusAnnulus a) :
    fderiv ℝ (liftChart sgn a) x (pushforwardChart sgn a χ x) =
      realPolyVecField χ (liftChart sgn a x) := by
  rw [(hasFDerivAt_liftChart sgn hx).fderiv]
  obtain ⟨hq_tor, hqz_pos⟩ := (mem_halfTorus_iff_sgn sgn).mp (liftChart_mem_halfTorus sgn hx)
  set q := liftChart sgn a x
  have hqz_ne : q 2 ≠ 0 := fun h0 ↦ by
    rw [show (liftChart sgn a x).ofLp 2 = 0 from h0, mul_zero] at hqz_pos; exact lt_irrefl 0 hqz_pos
  obtain ⟨K, hcof⟩ := isVecFieldOnTorus_iff.mp htorus
  have hev := congr_arg (fun P ↦ evalEuclidean P q) (hasCofactor_iff.mp hcof)
  rw [mkDerivation_torusPoly, evalEuclidean_mul, mem_torusSet_iff_evalEuclidean.mp hq_tor,
    mul_zero] at hev
  simp only [evalEuclidean_add, evalEuclidean_mul, evalEuclidean_sub, evalEuclidean_pow,
    evalEuclidean_C, evalEuclidean_X, evalEuclidean_ofNat] at hev
  have hq0 : q 0 = x 0 := by cases sgn <;> simp [q, liftChart]
  have hq1 : q 1 = x 1 := by cases sgn <;> simp [q, liftChart]
  have hw0 : pushforwardChart sgn a χ x 0 = evalEuclidean (χ 0) q := by
    cases sgn <;> simp [pushforwardChart, q, liftChart]
  have hw1 : pushforwardChart sgn a χ x 1 = evalEuclidean (χ 1) q := by
    cases sgn <;> simp [pushforwardChart, q, liftChart]
  ext i; fin_cases i
  · simp [proj2, hw0]
  · simp [proj2, hw1]
  · simp [proj2, hw0, hw1, ← hq0, ← hq1]; field_simp [hqz_ne]; linarith

/-- Differential-geometric pushforward compatibility on `upperHalfTorus a`. -/
theorem fderiv_liftUpper_pushforwardUpper {a : ℝ} {χ : Fin 3 → Poly3}
    (htorus : IsVecFieldOnTorus a χ) {x : ℝ²} (hx : x ∈ torusAnnulus a) :
    fderiv ℝ (liftUpper a) x (pushforwardUpper a χ x) = realPolyVecField χ (liftUpper a x) :=
  fderiv_liftChart_pushforwardChart true htorus hx

/-- Differential-geometric pushforward compatibility on `lowerHalfTorus a`. -/
theorem fderiv_liftLower_pushforwardLower {a : ℝ} {χ : Fin 3 → Poly3}
    (htorus : IsVecFieldOnTorus a χ) {x : ℝ²} (hx : x ∈ torusAnnulus a) :
    fderiv ℝ (liftLower a) x (pushforwardLower a χ x) = realPolyVecField χ (liftLower a x) :=
  fderiv_liftChart_pushforwardChart false htorus hx

private lemma isSingularPt_halfTorus_iff (sgn : Bool) {a : ℝ} {χ : Fin 3 → Poly3}
    (htorus : IsVecFieldOnTorus a χ) {q : ℝ³} (hq : q ∈ halfTorus sgn a) :
    IsSingularPt (realPolyVecField χ) q ↔ IsSingularPt (pushforwardChart sgn a χ) (projXY q) := by
  rw [isSingularPt_iff, isSingularPt_iff]; refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hl := liftChart_projXY sgn hq; have hz := realPolyVecField_eq_zero_iff.mp h0
    cases sgn <;> { dsimp [pushforwardChart]; dsimp [liftChart] at hl; ext i; fin_cases i <;>
      simp [hl, hz] }
  · have hf := fderiv_liftChart_pushforwardChart sgn htorus
      (projXY_mem_torusAnnulus_of_mem_halfTorus sgn hq)
    rwa [h0, map_zero, liftChart_projXY sgn hq, eq_comm] at hf
private lemma isIsolatedSingularPtOn_halfTorus_iff (sgn : Bool) {a : ℝ} {χ : Fin 3 → Poly3}
    (htorus : IsVecFieldOnTorus a χ) {q : ℝ³} (hq : q ∈ halfTorus sgn a) :
    IsIsolatedSingularPtOn (realPolyVecField χ) (torusSet a) q ↔
      IsIsolatedSingularPtOn (pushforwardChart sgn a χ) (torusAnnulus a) (projXY q) := by
  rw [isIsolatedSingularPtOn_iff, isIsolatedSingularPtOn_iff]
  obtain ⟨hq_tor, hqz⟩ := (mem_halfTorus_iff_sgn sgn).mp hq
  have hx := projXY_mem_torusAnnulus_of_mem_halfTorus sgn hq
  refine ⟨fun ⟨_, hs, U, hU, hiso⟩ ↦ ⟨hx, (isSingularPt_halfTorus_iff sgn htorus hq).mp hs, ?_⟩,
    fun ⟨_, hs, V, hV, hiso⟩ ↦ ⟨hq_tor, (isSingularPt_halfTorus_iff sgn htorus hq).mpr hs, ?_⟩⟩
  · have hpre := (contDiffAt_liftChart sgn hx).continuousAt.preimage_mem_nhds
      (by rwa [liftChart_projXY sgn hq])
    refine ⟨liftChart sgn a ⁻¹' U, hpre, fun y ⟨hy_ann, hyU⟩ hsy ↦ ?_⟩
    have hy_ht := liftChart_mem_halfTorus sgn hy_ann
    have hsp := (isSingularPt_halfTorus_iff sgn htorus hy_ht).mpr (by rwa [projXY_liftChart])
    have heq := hiso (liftChart sgn a y) ⟨((mem_halfTorus_iff_sgn sgn).mp hy_ht).1, hyU⟩ hsp
    simpa [projXY_liftChart] using congr_arg projXY heq
  · have hop := (isOpen_lt continuous_const (continuous_const.mul (proj3 2).continuous)).mem_nhds
      hqz
    have hpre := contDiff_projXY.continuous.continuousAt.preimage_mem_nhds hV
    refine ⟨{p : ℝ³ | 0 < sgnReal sgn * p 2} ∩ projXY ⁻¹' V, Filter.inter_mem hop hpre,
      fun p ⟨hp_tor, hp_sgn, hpV⟩ hsp ↦ ?_⟩
    have hp_ht := (mem_halfTorus_iff_sgn sgn).mpr ⟨hp_tor, hp_sgn⟩
    have heq := hiso (projXY p) ⟨projXY_mem_torusAnnulus_of_mem_halfTorus sgn hp_ht, hpV⟩
      ((isSingularPt_halfTorus_iff sgn htorus hp_ht).mp hsp)
    rw [← liftChart_projXY sgn hp_ht, heq, liftChart_projXY sgn hq]

/-- Isolated-singularity chart correspondence on `upperHalfTorus a` for tangent `χ`. -/
theorem isIsolatedSingularPtOn_upperHalfTorus_iff {a : ℝ} {χ : Fin 3 → Poly3}
    (htorus : IsVecFieldOnTorus a χ) {q : ℝ³} (hq : q ∈ upperHalfTorus a) :
    IsIsolatedSingularPtOn (realPolyVecField χ) (torusSet a) q ↔
      IsIsolatedSingularPtOn (pushforwardUpper a χ) (torusAnnulus a) (projXY q) :=
  isIsolatedSingularPtOn_halfTorus_iff true htorus hq

/-- Isolated-singularity chart correspondence on `lowerHalfTorus a` for tangent `χ`. -/
theorem isIsolatedSingularPtOn_lowerHalfTorus_iff {a : ℝ} {χ : Fin 3 → Poly3}
    (htorus : IsVecFieldOnTorus a χ) {q : ℝ³} (hq : q ∈ lowerHalfTorus a) :
    IsIsolatedSingularPtOn (realPolyVecField χ) (torusSet a) q ↔
      IsIsolatedSingularPtOn (pushforwardLower a χ) (torusAnnulus a) (projXY q) :=
  isIsolatedSingularPtOn_halfTorus_iff false htorus hq

end HalfTorusCharts

/-! ### 3. Planar Jacobian, Degenerate Trichotomy, Semicircle IVT, and Witnesses -/

section PlanarClassification

private noncomputable def planarRotBy (B : ℝ² → ℝ) (x : ℝ²) : ℝ² :=
  (B x * x 1) • EuclideanSpace.single 0 1 + (-B x * x 0) • EuclideanSpace.single 1 1
private lemma pushforwardChart_axialRotational_eq (sgn : Bool) (a : ℝ) (A : Poly3) :
    pushforwardChart sgn a ![A * X 1, -A * X 0, 0] =
      planarRotBy (fun x ↦ evalEuclidean A (liftChart sgn a x)) := by
  cases sgn <;> { ext x i; fin_cases i <;> simp [pushforwardChart, liftChart, planarRotBy] }
private lemma hasFDerivAt_planarRotBy {B : ℝ² → ℝ} {L : ℝ² →L[ℝ] ℝ} {p : ℝ²}
    (hB : HasFDerivAt B L p) :
    HasFDerivAt (planarRotBy B)
      ((p 1 • L + B p • proj2 1).smulRight (EuclideanSpace.single 0 1) +
        ((-p 0) • L - B p • proj2 0).smulRight (EuclideanSpace.single 1 1)) p :=
  (((hB.mul (proj2 1).hasFDerivAt).congr_fderiv (by ext w; simp [proj2]; ring)).smul_const _).add
    (((hB.neg.mul (proj2 0).hasFDerivAt).congr_fderiv (by ext w; simp [proj2]; ring)).smul_const _)
private lemma contDiffAt_eval_liftChart (sgn : Bool) {a : ℝ} (A : Poly3) {p : ℝ²}
    (hp : p ∈ torusAnnulus a) :
    ContDiffAt ℝ ∞ (fun x ↦ evalEuclidean A (liftChart sgn a x)) p :=
  (contDiff_evalEuclidean A).contDiffAt.comp p (contDiffAt_liftChart sgn hp)

private lemma hasFDerivAt_pushforwardChart_axialRotational (sgn : Bool) {a : ℝ} (A : Poly3)
    {q : ℝ³} (hq : q ∈ halfTorus sgn a) (hAq : evalEuclidean A q = 0) :
    let B := fun x ↦ evalEuclidean A (liftChart sgn a x); let p := projXY q
    HasFDerivAt (pushforwardChart sgn a ![A * X 1, -A * X 0, 0])
      ((p 1 • fderiv ℝ B p).smulRight (EuclideanSpace.single 0 1) +
        ((-p 0) • fderiv ℝ B p).smulRight (EuclideanSpace.single 1 1)) p := by
  dsimp only; set B := fun x ↦ evalEuclidean A (liftChart sgn a x); set p := projXY q
  have hp := projXY_mem_torusAnnulus_of_mem_halfTorus sgn hq
  have hdB : DifferentiableAt ℝ B p :=
    (contDiffAt_eval_liftChart sgn A hp).differentiableAt (by simp)
  have hBp : B p = 0 := by simpa [B, p, liftChart_projXY sgn hq] using hAq
  rw [pushforwardChart_axialRotational_eq]
  exact (hasFDerivAt_planarRotBy hdB.hasFDerivAt).congr_fderiv (by simp [hBp])
private lemma planarJacobianMatrix_pushforwardChart_axialRotational (sgn : Bool) {a : ℝ}
    (A : Poly3) {q : ℝ³} (hq : q ∈ halfTorus sgn a) (hAq : evalEuclidean A q = 0) :
    let B := fun x ↦ evalEuclidean A (liftChart sgn a x); let p := projXY q
    planarFieldJacobian (pushforwardChart sgn a ![A * X 1, -A * X 0, 0]) p =
      Matrix.of ![![fderiv ℝ B p (EuclideanSpace.single 0 1) * p 1,
          fderiv ℝ B p (EuclideanSpace.single 1 1) * p 1],
        ![-fderiv ℝ B p (EuclideanSpace.single 0 1) * p 0,
          -fderiv ℝ B p (EuclideanSpace.single 1 1) * p 0]] := by
  dsimp only; ext i j
  rw [planarFieldJacobian_apply,
    (hasFDerivAt_pushforwardChart_axialRotational sgn A hq hAq).fderiv]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Explicit `HasFDerivAt` of `pushforwardUpper a ![A * X 1, -A * X 0, 0]` at `p = projXY q` for
`q ∈ upperHalfTorus a` with `evalEuclidean A q = 0`. -/
theorem hasFDerivAt_pushforwardUpper_axialRotational {a : ℝ} (A : Poly3) {q : ℝ³}
    (hq : q ∈ upperHalfTorus a) (hAq : evalEuclidean A q = 0) :
    let B := fun x ↦ evalEuclidean A (liftUpper a x); let p := projXY q
    HasFDerivAt (pushforwardUpper a ![A * X 1, -A * X 0, 0])
      ((p 1 • fderiv ℝ B p).smulRight (EuclideanSpace.single 0 1) +
        ((-p 0) • fderiv ℝ B p).smulRight (EuclideanSpace.single 1 1)) p :=
  hasFDerivAt_pushforwardChart_axialRotational true A hq hAq

/-- Explicit `2 × 2` Jacobian matrix of `pushforwardUpper a ![A * X 1, -A * X 0, 0]` at
`p = projXY q` for `q ∈ upperHalfTorus a` with `evalEuclidean A q = 0`. -/
theorem planarJacobianMatrix_pushforwardUpper_axialRotational {a : ℝ} (A : Poly3) {q : ℝ³}
    (hq : q ∈ upperHalfTorus a) (hAq : evalEuclidean A q = 0) :
    let B := fun x ↦ evalEuclidean A (liftUpper a x); let p := projXY q
    planarFieldJacobian (pushforwardUpper a ![A * X 1, -A * X 0, 0]) p =
      Matrix.of ![![fderiv ℝ B p (EuclideanSpace.single 0 1) * p 1,
          fderiv ℝ B p (EuclideanSpace.single 1 1) * p 1],
        ![-fderiv ℝ B p (EuclideanSpace.single 0 1) * p 0,
          -fderiv ℝ B p (EuclideanSpace.single 1 1) * p 0]] :=
  planarJacobianMatrix_pushforwardChart_axialRotational true A hq hAq

/-- Vanishing Jacobian determinant of `pushforwardUpper a ![A * X 1, -A * X 0, 0]` at `projXY q`
whenever `q ∈ upperHalfTorus a` and `evalEuclidean A q = 0`. -/
theorem det_planarJacobianMatrix_pushforwardUpper_axialRotational {a : ℝ} (A : Poly3) {q : ℝ³}
    (hq : q ∈ upperHalfTorus a) (hAq : evalEuclidean A q = 0) :
    (planarFieldJacobian (pushforwardUpper a ![A * X 1, -A * X 0, 0]) (projXY q)).det = 0 := by
  rw [planarJacobianMatrix_pushforwardUpper_axialRotational A hq hAq, Matrix.det_fin_two_of]; ring

/-- Explicit `HasFDerivAt` of `pushforwardLower a ![A * X 1, -A * X 0, 0]` at `p = projXY q` for
`q ∈ lowerHalfTorus a` with `evalEuclidean A q = 0`. -/
theorem hasFDerivAt_pushforwardLower_axialRotational {a : ℝ} (A : Poly3) {q : ℝ³}
    (hq : q ∈ lowerHalfTorus a) (hAq : evalEuclidean A q = 0) :
    let B := fun x ↦ evalEuclidean A (liftLower a x); let p := projXY q
    HasFDerivAt (pushforwardLower a ![A * X 1, -A * X 0, 0])
      ((p 1 • fderiv ℝ B p).smulRight (EuclideanSpace.single 0 1) +
        ((-p 0) • fderiv ℝ B p).smulRight (EuclideanSpace.single 1 1)) p :=
  hasFDerivAt_pushforwardChart_axialRotational false A hq hAq

/-- Explicit `2 × 2` Jacobian matrix of `pushforwardLower a ![A * X 1, -A * X 0, 0]` at
`p = projXY q` for `q ∈ lowerHalfTorus a` with `evalEuclidean A q = 0`. -/
theorem planarJacobianMatrix_pushforwardLower_axialRotational {a : ℝ} (A : Poly3) {q : ℝ³}
    (hq : q ∈ lowerHalfTorus a) (hAq : evalEuclidean A q = 0) :
    let B := fun x ↦ evalEuclidean A (liftLower a x); let p := projXY q
    planarFieldJacobian (pushforwardLower a ![A * X 1, -A * X 0, 0]) p =
      Matrix.of ![![fderiv ℝ B p (EuclideanSpace.single 0 1) * p 1,
          fderiv ℝ B p (EuclideanSpace.single 1 1) * p 1],
        ![-fderiv ℝ B p (EuclideanSpace.single 0 1) * p 0,
          -fderiv ℝ B p (EuclideanSpace.single 1 1) * p 0]] :=
  planarJacobianMatrix_pushforwardChart_axialRotational false A hq hAq

/-- Vanishing Jacobian determinant of `pushforwardLower a ![A * X 1, -A * X 0, 0]` at `projXY q`
whenever `q ∈ lowerHalfTorus a` and `evalEuclidean A q = 0`. -/
theorem det_planarJacobianMatrix_pushforwardLower_axialRotational {a : ℝ} (A : Poly3) {q : ℝ³}
    (hq : q ∈ lowerHalfTorus a) (hAq : evalEuclidean A q = 0) :
    (planarFieldJacobian (pushforwardLower a ![A * X 1, -A * X 0, 0]) (projXY q)).det = 0 := by
  rw [planarJacobianMatrix_pushforwardLower_axialRotational A hq hAq, Matrix.det_fin_two_of]; ring

private lemma pushforwardChart_singularPt_classification (sgn : Bool) {a : ℝ} (ha : 1 < a)
    (A : Poly3) {q : ℝ³} (hq : q ∈ halfTorus sgn a)
    (hsing : IsSingularPt (realPolyVecField ![A * X 1, -A * X 0, 0]) q) :
    let F := pushforwardChart sgn a ![A * X 1, -A * X 0, 0]; let x := projXY q
    (planarDiv F x ≠ 0 → IsSemiHyperbolicPlanarEq F x) ∧
      (planarDiv F x = 0 → IsNilpotentPlanarEq F x ∨ IsLinearlyZeroPlanarEq F x) ∧
      ¬ IsHyperbolicPlanarEq F x ∧ ¬ (IsSemiHyperbolicPlanarEq F x ∧ IsNilpotentPlanarEq F x) ∧
      ¬ (IsSemiHyperbolicPlanarEq F x ∧ IsLinearlyZeroPlanarEq F x) ∧
      ¬ (IsNilpotentPlanarEq F x ∧ IsLinearlyZeroPlanarEq F x) := by
  dsimp only; set F := pushforwardChart sgn a ![A * X 1, -A * X 0, 0]; set x := projXY q
  have hAq := (isSingularPt_axialRotational_iff_of_mem_torusSet ha A
    ((mem_halfTorus_iff_sgn sgn).mp hq).1).mp hsing
  have htorus := isVecFieldOnTorus_iff.mpr ⟨0, hasCofactor_axialRotational_torusPoly a A⟩
  have hp0 := isSingularPt_iff.mp ((isSingularPt_halfTorus_iff sgn htorus hq).mp hsing)
  have hd := (hasFDerivAt_pushforwardChart_axialRotational sgn A hq hAq).differentiableAt
  have hdet : (planarFieldJacobian F x).det = 0 := by
    rw [planarJacobianMatrix_pushforwardChart_axialRotational sgn A hq hAq, Matrix.det_fin_two_of]
    ring
  obtain ⟨hnhyp, htri, h12, h13, h23⟩ := planar_equilibrium_degenerate_trichotomy hd hp0 hdet
  exact ⟨fun hdiv ↦ isSemiHyperbolicPlanarEq_iff_det_eq_zero_and_planarDiv_ne_zero.mpr
      ⟨hd, hp0, hdet, hdiv⟩,
    fun hdiv0 ↦ htri.resolve_left fun hsh ↦
      (isSemiHyperbolicPlanarEq_iff_det_eq_zero_and_planarDiv_ne_zero.mp hsh).2.2.2 hdiv0,
    hnhyp, h12, h13, h23⟩

/-- Generalized planar equilibrium classification on `upperHalfTorus a` (`1 < a`): for any singular
point `q ∈ torusSet a` of `![A * X 1, -A * X 0, 0]` with `0 < q 2`, `projXY q` is never hyperbolic,
is semi-hyperbolic when `planarDiv ≠ 0`, and is mutually exclusively nilpotent or linearly zero
when `planarDiv = 0`. -/
theorem pushforwardUpper_singularPt_classification {a : ℝ} (ha : 1 < a) (A : Poly3) {q : ℝ³}
    (hq : q ∈ torusSet a) (hqz : 0 < q 2)
    (hsing : IsSingularPt (realPolyVecField ![A * X 1, -A * X 0, 0]) q) :
    let 𝒳 := pushforwardUpper a ![A * X 1, -A * X 0, 0]; let p := projXY q
    (planarDiv 𝒳 p ≠ 0 → IsSemiHyperbolicPlanarEq 𝒳 p) ∧
      (planarDiv 𝒳 p = 0 → IsNilpotentPlanarEq 𝒳 p ∨ IsLinearlyZeroPlanarEq 𝒳 p) ∧
      ¬ IsHyperbolicPlanarEq 𝒳 p ∧ ¬ (IsSemiHyperbolicPlanarEq 𝒳 p ∧ IsNilpotentPlanarEq 𝒳 p) ∧
      ¬ (IsSemiHyperbolicPlanarEq 𝒳 p ∧ IsLinearlyZeroPlanarEq 𝒳 p) ∧
      ¬ (IsNilpotentPlanarEq 𝒳 p ∧ IsLinearlyZeroPlanarEq 𝒳 p) :=
  pushforwardChart_singularPt_classification true ha A (mem_upperHalfTorus_iff.mpr ⟨hq, hqz⟩) hsing

/-- Generalized planar equilibrium classification on `lowerHalfTorus a` (`1 < a`): for any singular
point `q ∈ torusSet a` of `![A * X 1, -A * X 0, 0]` with `q 2 < 0`, `projXY q` is never hyperbolic,
is semi-hyperbolic when `planarDiv ≠ 0`, and is mutually exclusively nilpotent or linearly zero
when `planarDiv = 0`. -/
theorem pushforwardLower_singularPt_classification {a : ℝ} (ha : 1 < a) (A : Poly3) {q : ℝ³}
    (hq : q ∈ torusSet a) (hqz : q 2 < 0)
    (hsing : IsSingularPt (realPolyVecField ![A * X 1, -A * X 0, 0]) q) :
    let 𝒳 := pushforwardLower a ![A * X 1, -A * X 0, 0]; let p := projXY q
    (planarDiv 𝒳 p ≠ 0 → IsSemiHyperbolicPlanarEq 𝒳 p) ∧
      (planarDiv 𝒳 p = 0 → IsNilpotentPlanarEq 𝒳 p ∨ IsLinearlyZeroPlanarEq 𝒳 p) ∧
      ¬ IsHyperbolicPlanarEq 𝒳 p ∧ ¬ (IsSemiHyperbolicPlanarEq 𝒳 p ∧ IsNilpotentPlanarEq 𝒳 p) ∧
      ¬ (IsSemiHyperbolicPlanarEq 𝒳 p ∧ IsLinearlyZeroPlanarEq 𝒳 p) ∧
      ¬ (IsNilpotentPlanarEq 𝒳 p ∧ IsLinearlyZeroPlanarEq 𝒳 p) :=
  pushforwardChart_singularPt_classification false ha A (mem_lowerHalfTorus_iff.mpr ⟨hq, hqz⟩) hsing

/-- Divergence classification of isolated singular points of `![A * X 1, -A * X 0, 0]` on
`torusSet a` (`1 < a`) in `0 < q 2`. -/
theorem pushforwardUpper_isolatedSingularPt_trichotomy {a : ℝ} (ha : 1 < a) (A : Poly3) {q : ℝ³}
    (hqz : 0 < q 2)
    (hiso : IsIsolatedSingularPtOn (realPolyVecField ![A * X 1, -A * X 0, 0]) (torusSet a) q) :
    let 𝒳 := pushforwardUpper a ![A * X 1, -A * X 0, 0]; let p := projXY q
    (planarDiv 𝒳 p ≠ 0 → IsSemiHyperbolicPlanarEq 𝒳 p) ∧
      (planarDiv 𝒳 p = 0 → IsNilpotentPlanarEq 𝒳 p ∨ IsLinearlyZeroPlanarEq 𝒳 p) :=
  let ⟨hq, hsing, _⟩ := isIsolatedSingularPtOn_iff.mp hiso
  let hc := pushforwardUpper_singularPt_classification ha A hq hqz hsing; ⟨hc.1, hc.2.1⟩

/-- Divergence classification of isolated singular points of `![A * X 1, -A * X 0, 0]` on
`torusSet a` (`1 < a`) in `q 2 < 0`. -/
theorem pushforwardLower_isolatedSingularPt_trichotomy {a : ℝ} (ha : 1 < a) (A : Poly3) {q : ℝ³}
    (hqz : q 2 < 0)
    (hiso : IsIsolatedSingularPtOn (realPolyVecField ![A * X 1, -A * X 0, 0]) (torusSet a) q) :
    let 𝒳 := pushforwardLower a ![A * X 1, -A * X 0, 0]; let p := projXY q
    (planarDiv 𝒳 p ≠ 0 → IsSemiHyperbolicPlanarEq 𝒳 p) ∧
      (planarDiv 𝒳 p = 0 → IsNilpotentPlanarEq 𝒳 p ∨ IsLinearlyZeroPlanarEq 𝒳 p) :=
  let ⟨hq, hsing, _⟩ := isIsolatedSingularPtOn_iff.mp hiso
  let hc := pushforwardLower_singularPt_classification ha A hq hqz hsing; ⟨hc.1, hc.2.1⟩

/-- Semicircle intermediate-value theorem for planar isolated zeros: if `B : ℝ² → ℝ` is
differentiable at `p`, continuous near `p`, vanishes at `p`, and has `p` as an isolated zero,
then `fderiv ℝ B p = 0`. -/
theorem fderiv_eq_zero_of_isolated_zero {B : ℝ² → ℝ} {p : ℝ²}
    (hd : DifferentiableAt ℝ B p) (hcont : ∀ᶠ x in nhds p, ContinuousAt B x) (hp0 : B p = 0)
    (hiso : ∃ U ∈ nhds p, ∀ x ∈ U, B x = 0 → x = p) : fderiv ℝ B p = 0 := by
  by_contra hL_ne; set L := fderiv ℝ B p
  obtain ⟨w₀, hw₀⟩ : ∃ w : ℝ², L w ≠ 0 := by
    by_contra! hall; exact hL_ne (ContinuousLinearMap.ext hall)
  obtain ⟨w₁, hw₁_pos⟩ : ∃ w : ℝ², 0 < L w :=
    (lt_or_gt_of_ne hw₀).elim (fun hlt ↦ ⟨-w₀, by simp [hlt]⟩) (fun hgt ↦ ⟨w₀, hgt⟩)
  have hnw₁ : 0 < ‖w₁‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hw₁_pos
  let u : ℝ² := ‖w₁‖⁻¹ • w₁
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hn : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnw₁.ne']
    have hsq := EuclideanSpace.real_norm_sq_eq u
    rw [hn, one_pow, Fin.sum_univ_two] at hsq; linarith
  have hLu : 0 < L u := by
    change 0 < L (‖w₁‖⁻¹ • w₁); rw [map_smul, smul_eq_mul]; exact mul_pos (inv_pos.mpr hnw₁) hw₁_pos
  let v : ℝ → ℝ² := fun θ ↦ Real.cos θ • u + Real.sin θ • (!₂[-u 1, u 0] : ℝ²)
  have hv_norm : ∀ θ : ℝ, ‖v θ‖ = 1 := fun θ ↦ by
    have hsq : ‖v θ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (Real.cos θ * u 0 + Real.sin θ * -u 1) ^ 2 + (Real.cos θ * u 1 + Real.sin θ * u 0) ^ 2
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq, hu_sq, mul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  obtain ⟨U, hU, hU_iso⟩ := hiso
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU
    (Filter.inter_mem hcont ((hasFDerivAt_iff_isLittleO.mp hd.hasFDerivAt).bound (half_pos hLu))))
  let r : ℝ := δ / 2; have hr_pos : 0 < r := half_pos hδ_pos
  let γ : ℝ → ℝ² := fun θ ↦ p + r • v θ
  have hγ_sub : ∀ θ : ℝ, ‖γ θ - p‖ = r := fun θ ↦ by
    simp [γ, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hv_norm θ]
  have hγ_ball : ∀ θ : ℝ, γ θ ∈ Metric.ball p δ := fun θ ↦ by
    rw [Metric.mem_ball, dist_eq_norm, hγ_sub θ]; exact half_lt_self hδ_pos
  have hγ_cont : Continuous γ := (((Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)).const_smul r).const_add p
  have hBγ_cont : ContinuousOn (fun θ ↦ B (γ θ)) (Set.Icc 0 Real.pi) := fun θ _ ↦
    ((hball (hγ_ball θ)).2.1.comp_continuousWithinAt hγ_cont.continuousWithinAt)
  have hB0_pos : 0 < B (γ 0) := by
    have hb : ‖B (γ 0) - B p - L (γ 0 - p)‖ ≤ L u / 2 * ‖γ 0 - p‖ := (hball (hγ_ball 0)).2.2
    have hγ0 : γ 0 - p = r • u := by simp [γ, v]
    rw [hγ0, hp0, sub_zero, map_smul, smul_eq_mul, Real.norm_eq_abs,
      show ‖r • u‖ = r by simpa [hγ0] using hγ_sub 0] at hb; nlinarith [(abs_le.mp hb).1]
  have hBpi_neg : B (γ Real.pi) < 0 := by
    have hb : ‖B (γ Real.pi) - B p - L (γ Real.pi - p)‖ ≤ L u / 2 * ‖γ Real.pi - p‖ :=
      (hball (hγ_ball Real.pi)).2.2
    have hγpi : γ Real.pi - p = -(r • u) := by simp [γ, v]
    rw [hγpi, hp0, sub_zero, map_neg, map_smul, smul_eq_mul, sub_neg_eq_add, Real.norm_eq_abs,
      show ‖-(r • u)‖ = r by simpa [hγpi] using hγ_sub Real.pi] at hb; nlinarith [(abs_le.mp hb).2]
  obtain ⟨θ₀, _, hBθ₀⟩ := intermediate_value_Icc' Real.pi_pos.le hBγ_cont ⟨hBpi_neg.le, hB0_pos.le⟩
  have heq : γ θ₀ = p := hU_iso (γ θ₀) (hball (hγ_ball θ₀)).1 hBθ₀
  have h0_norm : ‖γ θ₀ - p‖ = 0 := by simp [heq]
  linarith [hγ_sub θ₀]

/-- `C^1` specialization of `fderiv_eq_zero_of_isolated_zero`: if `ContDiffAt ℝ 1 B p`, `B p = 0`,
and `p` is an isolated zero of `B`, then `fderiv ℝ B p = 0`. -/
theorem fderiv_eq_zero_of_contDiffAt_isolated_zero {B : ℝ² → ℝ} {p : ℝ²}
    (hB : ContDiffAt ℝ 1 B p) (hp0 : B p = 0) (hiso : ∃ U ∈ nhds p, ∀ x ∈ U, B x = 0 → x = p) :
    fderiv ℝ B p = 0 :=
  fderiv_eq_zero_of_isolated_zero hB.differentiableAt_one
    ((hB.eventually (by simp)).mono fun _ hx ↦ hx.continuousAt) hp0 hiso

private lemma isLinearlyZeroPlanarEq_pushforwardChart_of_isolated (sgn : Bool) {a : ℝ}
    (ha : 1 < a) (A : Poly3) {q : ℝ³} (hq_ht : q ∈ halfTorus sgn a)
    (hiso : IsIsolatedSingularPtOn (realPolyVecField ![A * X 1, -A * X 0, 0]) (torusSet a) q) :
    IsLinearlyZeroPlanarEq (pushforwardChart sgn a ![A * X 1, -A * X 0, 0]) (projXY q) := by
  obtain ⟨⟨_, hAq⟩, U, hU, hU_iso⟩ := (isIsolatedSingularPtOn_axialRotational_iff ha A q).mp hiso
  obtain ⟨_, hsing, _⟩ := isIsolatedSingularPtOn_iff.mp hiso
  set p := projXY q; set B := fun x ↦ evalEuclidean A (liftChart sgn a x)
  have hp : p ∈ torusAnnulus a := projXY_mem_torusAnnulus_of_mem_halfTorus sgn hq_ht
  have hB_cd : ContDiffAt ℝ 1 B p := (contDiffAt_eval_liftChart sgn A hp).of_le (by simp)
  have hBp : B p = 0 := by simpa [B, p, liftChart_projXY sgn hq_ht] using hAq
  have hV : torusAnnulus a ∩ liftChart sgn a ⁻¹' U ∈ nhds p :=
    Filter.inter_mem ((isOpen_torusAnnulus a).mem_nhds hp)
      ((contDiffAt_liftChart sgn hp).continuousAt.preimage_mem_nhds
        (by rwa [liftChart_projXY sgn hq_ht]))
  have hf0 : fderiv ℝ B p = 0 := fderiv_eq_zero_of_contDiffAt_isolated_zero hB_cd hBp
    ⟨torusAnnulus a ∩ liftChart sgn a ⁻¹' U, hV, fun x ⟨hx_ann, hxU⟩ hBx ↦ by
      have hx_tor := ((mem_halfTorus_iff_sgn sgn).mp (liftChart_mem_halfTorus sgn hx_ann)).1
      simpa [p, projXY_liftChart] using congr_arg projXY (hU_iso (liftChart sgn a x)
        ⟨⟨hx_tor, hBx⟩, hxU⟩)⟩
  have htorus := isVecFieldOnTorus_iff.mpr ⟨0, hasCofactor_axialRotational_torusPoly a A⟩
  refine isLinearlyZeroPlanarEq_iff.mpr
    ⟨(hasFDerivAt_pushforwardChart_axialRotational sgn A hq_ht hAq).differentiableAt,
      isSingularPt_iff.mp ((isSingularPt_halfTorus_iff sgn htorus hq_ht).mp hsing), ?_⟩
  rw [planarJacobianMatrix_pushforwardChart_axialRotational sgn A hq_ht hAq]; dsimp only
  rw [show fderiv ℝ (fun x ↦ evalEuclidean A (liftChart sgn a x)) (projXY q) = 0 from hf0]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- At any genuine isolated singular point `q` (`0 < q 2`) of `![A * X 1, -A * X 0, 0]` on
`torusSet a` (`1 < a`), `pushforwardUpper a ![A * X 1, -A * X 0, 0]` is automatically linearly
zero at `projXY q`. -/
theorem isLinearlyZeroPlanarEq_pushforwardUpper_of_isIsolatedSingularPtOn {a : ℝ} (ha : 1 < a)
    (A : Poly3) {q : ℝ³} (hqz : 0 < q 2)
    (hiso : IsIsolatedSingularPtOn (realPolyVecField ![A * X 1, -A * X 0, 0]) (torusSet a) q) :
    IsLinearlyZeroPlanarEq (pushforwardUpper a ![A * X 1, -A * X 0, 0]) (projXY q) :=
  isLinearlyZeroPlanarEq_pushforwardChart_of_isolated true ha A
    (mem_upperHalfTorus_iff.mpr ⟨(isIsolatedSingularPtOn_iff.mp hiso).1, hqz⟩) hiso

/-- At any genuine isolated singular point `q` (`q 2 < 0`) of `![A * X 1, -A * X 0, 0]` on
`torusSet a` (`1 < a`), `pushforwardLower a ![A * X 1, -A * X 0, 0]` is automatically linearly
zero at `projXY q`. -/
theorem isLinearlyZeroPlanarEq_pushforwardLower_of_isIsolatedSingularPtOn {a : ℝ} (ha : 1 < a)
    (A : Poly3) {q : ℝ³} (hqz : q 2 < 0)
    (hiso : IsIsolatedSingularPtOn (realPolyVecField ![A * X 1, -A * X 0, 0]) (torusSet a) q) :
    IsLinearlyZeroPlanarEq (pushforwardLower a ![A * X 1, -A * X 0, 0]) (projXY q) :=
  isLinearlyZeroPlanarEq_pushforwardChart_of_isolated false ha A
    (mem_lowerHalfTorus_iff.mpr ⟨(isIsolatedSingularPtOn_iff.mp hiso).1, hqz⟩) hiso

/-! ### 4. Concrete Intended-Domain Equilibrium Witnesses on `upperHalfTorus a` -/

private lemma mem_upperHalfTorus_crest (a : ℝ) : (!₂[a, 0, 1] : ℝ³) ∈ upperHalfTorus a := by
  rw [mem_upperHalfTorus_iff, mem_torusSet_iff]; simp

/-- Intended-domain witness 1 (`1 < a`): for `A₁ = X 1`, the upper crest point `!₂[a, 0, 1]` lies
on `upperHalfTorus a`, is a singular point of `![X 1 * X 1, -(X 1) * X 0, 0]`, and its planar
pushforward has divergence `-a ≠ 0` and is semi-hyperbolic at `projXY !₂[a, 0, 1]`. -/
theorem witness_semiHyperbolic_upperHalfTorus {a : ℝ} (ha : 1 < a) :
    let q₀ : ℝ³ := !₂[a, 0, 1]; let χ : Fin 3 → Poly3 := ![X 1 * X 1, -(X 1) * X 0, 0]
    q₀ ∈ upperHalfTorus a ∧ IsSingularPt (realPolyVecField χ) q₀ ∧
      planarDiv (pushforwardUpper a χ) (projXY q₀) = -a ∧
      IsSemiHyperbolicPlanarEq (pushforwardUpper a χ) (projXY q₀) := by
  dsimp only; have hup := mem_upperHalfTorus_crest a
  obtain ⟨htor, hqz⟩ := mem_upperHalfTorus_iff.mp hup
  have hAq : evalEuclidean (X 1 : Poly3) !₂[a, 0, 1] = 0 := by simp
  have hsing := (isSingularPt_axialRotational_iff_of_mem_torusSet ha (X 1) htor).mpr hAq
  have hdiv : planarDiv (pushforwardUpper a ![X 1 * X 1, -(X 1) * X 0, 0])
      (projXY !₂[a, 0, 1]) = -a := by
    rw [planarDiv_def, planarJacobianMatrix_pushforwardUpper_axialRotational (X 1) hup hAq]
    dsimp only
    rw [show (fun x : ℝ² ↦ evalEuclidean (X 1 : Poly3) (liftUpper a x)) = proj2 1 by
      ext x; simp [proj2], (proj2 1).fderiv, Matrix.trace_fin_two_of]
    simp [proj2]
  exact ⟨hup, hsing, hdiv,
    (pushforwardUpper_singularPt_classification ha (X 1) htor hqz hsing).1 (by linarith)⟩

/-- Intended-domain witness 2 (`1 < a`): for `A₂ = X 0 - C a`, the upper crest point `!₂[a, 0, 1]`
lies on `upperHalfTorus a`, is a singular point of `![(X 0 - C a) * X 1, -(X 0 - C a) * X 0, 0]`,
and its planar pushforward has divergence `0` and is nilpotent at `projXY !₂[a, 0, 1]`. -/
theorem witness_nilpotent_upperHalfTorus {a : ℝ} (ha : 1 < a) :
    let q₀ : ℝ³ := !₂[a, 0, 1]; let A₂ : Poly3 := X 0 - C a
    let χ : Fin 3 → Poly3 := ![A₂ * X 1, -A₂ * X 0, 0]
    q₀ ∈ upperHalfTorus a ∧ IsSingularPt (realPolyVecField χ) q₀ ∧
      planarDiv (pushforwardUpper a χ) (projXY q₀) = 0 ∧
      IsNilpotentPlanarEq (pushforwardUpper a χ) (projXY q₀) := by
  dsimp only; set A₂ : Poly3 := X 0 - C a; have hup := mem_upperHalfTorus_crest a
  obtain ⟨htor, hqz⟩ := mem_upperHalfTorus_iff.mp hup
  have hAq : evalEuclidean A₂ !₂[a, 0, 1] = 0 := by simp [A₂]
  have hsing := (isSingularPt_axialRotational_iff_of_mem_torusSet ha A₂ htor).mpr hAq
  have hJ := planarJacobianMatrix_pushforwardUpper_axialRotational A₂ hup hAq; dsimp only at hJ
  rw [show fderiv ℝ (fun x : ℝ² ↦ evalEuclidean A₂ (liftUpper a x))
      (projXY !₂[a, 0, 1]) = proj2 0 by
    rw [show (fun x : ℝ² ↦ evalEuclidean A₂ (liftUpper a x)) = fun x ↦ x 0 - a by ext x; simp [A₂]]
    exact ((proj2 0).hasFDerivAt.sub_const a).fderiv] at hJ
  have hdiv : planarDiv (pushforwardUpper a ![A₂ * X 1, -A₂ * X 0, 0])
      (projXY !₂[a, 0, 1]) = 0 := by rw [planarDiv_def, hJ, Matrix.trace_fin_two_of]; simp [proj2]
  have hJ_ne : planarFieldJacobian (pushforwardUpper a ![A₂ * X 1, -A₂ * X 0, 0])
      (projXY !₂[a, 0, 1]) ≠ 0 := fun h0 ↦ by
    have h10 := congr_fun (congr_fun h0 1) 0; rw [hJ] at h10; simp [proj2] at h10; linarith
  exact ⟨hup, hsing, hdiv, ((pushforwardUpper_singularPt_classification ha A₂ htor hqz hsing).2.1
    hdiv).resolve_right fun hlz ↦ hJ_ne (isLinearlyZeroPlanarEq_iff.mp hlz).2.2⟩

/-- Intended-domain witness 3 (`1 < a`): for `A₃ = (X 0 - C a)² + X 1² + (X 2 - 1)²`, the upper
crest point `!₂[a, 0, 1]` is a genuine isolated singular point of `![A₃ * X 1, -A₃ * X 0, 0]` on
`torusSet a`, and its planar pushforward is linearly zero at `projXY !₂[a, 0, 1]`. -/
theorem witness_isolated_linearlyZero_upperHalfTorus {a : ℝ} (ha : 1 < a) :
    let q₀ : ℝ³ := !₂[a, 0, 1]; let A₃ : Poly3 := (X 0 - C a) ^ 2 + X 1 ^ 2 + (X 2 - 1) ^ 2
    let χ : Fin 3 → Poly3 := ![A₃ * X 1, -A₃ * X 0, 0]
    q₀ ∈ upperHalfTorus a ∧ IsIsolatedSingularPtOn (realPolyVecField χ) (torusSet a) q₀ ∧
      IsLinearlyZeroPlanarEq (pushforwardUpper a χ) (projXY q₀) := by
  dsimp only; set A₃ : Poly3 := (X 0 - C a) ^ 2 + X 1 ^ 2 + (X 2 - 1) ^ 2
  have hup := mem_upperHalfTorus_crest a; obtain ⟨htor, hqz⟩ := mem_upperHalfTorus_iff.mp hup
  have hiso : IsIsolatedSingularPtOn (realPolyVecField ![A₃ * X 1, -A₃ * X 0, 0])
      (torusSet a) !₂[a, 0, 1] := by
    rw [isIsolatedSingularPtOn_axialRotational_iff ha A₃]
    refine ⟨⟨htor, by simp [A₃]⟩, Set.univ, Filter.univ_mem, fun p ⟨⟨_, hpA⟩, _⟩ ↦ ?_⟩
    simp only [A₃, evalEuclidean_add, evalEuclidean_pow, evalEuclidean_sub, evalEuclidean_X,
      evalEuclidean_C, evalEuclidean_one] at hpA
    ext i; fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (p 0 - a), sq_nonneg (p 1), sq_nonneg (p 2 - 1)]
  exact ⟨hup, hiso,
    isLinearlyZeroPlanarEq_pushforwardUpper_of_isIsolatedSingularPtOn ha A₃ hqz hiso⟩

end PlanarClassification
end Papers.arxiv_2401_07843
