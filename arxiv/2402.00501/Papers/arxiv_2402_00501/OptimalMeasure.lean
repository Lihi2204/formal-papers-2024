module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Equivalence of the Empirical Risk Minimization to Regularization
   on the Family of f-Divergences", arXiv:2402.00501 (v2), https://arxiv.org/abs/2402.00501v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2402_00501.EmpiricalRisk

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Solution to the ERM-$f$DR Problem

This module formalizes Section III-C of `arXiv:2402.00501v2` (Theorem 1): the admissible
multiplier set $\mathcal{B}$, the optimal Radon–Nikodym density and measure
$P_{Q, \boldsymbol{z}}^{(f, \lambda)}$, the exact Bregman-divergence objective decomposition,
unique global optimality over $\triangle_Q(\mathcal{M})$ (both in real Bochner form and in
extended-real `EReal` form via `InformationTheory.fDiv`), and uniqueness of $\beta$, under standard
Lean axioms. Topological-support formulations, automatic integrability under $Q$-integrable
empirical risk, Lebesgue-integral (`ermFDRObjectiveLIntegral`) optimality, Corollary 1 (mutual
absolute continuity and support preservation), and continuous non-vacuity witnesses live in
`Papers.arxiv_2402_00501.Theorem1Corollaries`.

## Main declarations

- `Papers.arxiv_2402_00501.validBetaSet`, `Papers.arxiv_2402_00501.validBetaSetUniv`,
  `Papers.arxiv_2402_00501.ermFDROptimalDensity`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure`: the normalization-parameter set $\mathcal{B}$,
  optimal Radon–Nikodym density
  $\dot{f}^{-1}(-(\beta + \mathsf{L}_{\boldsymbol{z}}(\theta))/\lambda)$,
  and optimal probability measure $P_{Q, \boldsymbol{z}}^{(f, \lambda)}$.
- `Papers.arxiv_2402_00501.integrable_ermFDROptimalDensity_of_integral_eq_one`,
  `Papers.arxiv_2402_00501.strictConvexOn_supporting_line_of_hasDerivAt`,
  `Papers.arxiv_2402_00501.ermFDRObjective_sub_optimal_eq_integral`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_isUniqueMinimizer`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_isUniqueMinimizer_Ioi`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_fDiv_isUniqueMinimizer`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top`,
  `Papers.arxiv_2402_00501.unique_beta_of_integral_eq_one`: Bregman-gap decomposition, unique
  global optimality of $P_{Q, \boldsymbol{z}}^{(f, \lambda)}$ for the ERM-$f$DR problem, and
  uniqueness of the normalization multiplier $\beta$.

## Source correspondence

Corresponds to `ISIT_2024a__Arxiv_V2.tex`, Section III-C
(Theorem 1 `\label{Theo_f_ERMRadNik}`, Eqs. `\label{EqDefSetB}`–`\label{EqGenpdffDv}`):
`validBetaSet`, `validBetaSetUniv`, `ermFDROptimalDensity`, `ermFDROptimalMeasure`,
`integrable_ermFDROptimalDensity_of_integral_eq_one`, `ermFDROptimalMeasure_isUniqueMinimizer`,
`ermFDROptimalMeasure_isUniqueMinimizer_Ioi`, `ermFDROptimalMeasure_fDiv_isUniqueMinimizer`,
`ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top`,
`unique_beta_of_integral_eq_one`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_00501

variable {M : Type*} [MeasurableSpace M]

/-! ### Section III-C: Solution to the ERM-$f$DR Problem (Theorem 1 and Corollary 1) -/

/-- The admissible multiplier set
$\mathcal{B} = \{t \in \mathbb{R} : \forall \theta \in \mathrm{supp}\,Q,\;
0 < \dot{f}^{-1}(-(t + L(\theta))/\lambda)\}$
over the topological support of the reference measure $Q$. -/
def validBetaSet [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (lam : ℝ) : Set ℝ :=
  {t : ℝ | ∀ θ ∈ Q.support, 0 < fDerivInv (-(t + L θ) / lam)}

/-- Definitional formula for `validBetaSet`. -/
theorem validBetaSet_def [TopologicalSpace M] (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (lam : ℝ) :
    validBetaSet Q L fDerivInv lam =
      {t : ℝ | ∀ θ ∈ Q.support, 0 < fDerivInv (-(t + L θ) / lam)} := by rfl

/-- Membership characterization for `validBetaSet`. -/
@[simp, grind =]
theorem mem_validBetaSet_iff [TopologicalSpace M] {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {lam t : ℝ} :
    t ∈ validBetaSet Q L fDerivInv lam ↔
      ∀ θ ∈ Q.support, 0 < fDerivInv (-(t + L θ) / lam) := by rfl

/-- Topology-free universal admissible multiplier set
$\mathcal{B}_{\mathrm{univ}} = \{t \in \mathbb{R} : \forall \theta \in \mathcal{M},\;
0 < \dot{f}^{-1}(-(t + L(\theta))/\lambda)\}$. -/
def validBetaSetUniv (L : M → ℝ) (fDerivInv : ℝ → ℝ) (lam : ℝ) : Set ℝ :=
  {t : ℝ | ∀ θ : M, 0 < fDerivInv (-(t + L θ) / lam)}

omit [MeasurableSpace M] in
/-- Definitional formula for `validBetaSetUniv`. -/
theorem validBetaSetUniv_def (L : M → ℝ) (fDerivInv : ℝ → ℝ) (lam : ℝ) :
    validBetaSetUniv L fDerivInv lam =
      {t : ℝ | ∀ θ : M, 0 < fDerivInv (-(t + L θ) / lam)} := by rfl

omit [MeasurableSpace M] in
/-- Membership characterization for `validBetaSetUniv`. -/
@[simp, grind =]
theorem mem_validBetaSetUniv_iff {L : M → ℝ} {fDerivInv : ℝ → ℝ} {lam t : ℝ} :
    t ∈ validBetaSetUniv L fDerivInv lam ↔
      ∀ θ : M, 0 < fDerivInv (-(t + L θ) / lam) := by rfl

/-- Every universally valid parameter $t \in \mathcal{B}_{\mathrm{univ}}$ belongs to
$\mathcal{B}$. -/
theorem validBetaSetUniv_subset_validBetaSet [TopologicalSpace M] (Q : Measure M)
    (L : M → ℝ) (fDerivInv : ℝ → ℝ) (lam : ℝ) :
    validBetaSetUniv L fDerivInv lam ⊆ validBetaSet Q L fDerivInv lam :=
  fun _ ht θ _ ↦ ht θ

/-- When $Q$ has full topological support ($\mathrm{supp}\,Q = \mathcal{M}$), `validBetaSet` and
`validBetaSetUniv` coincide. -/
theorem validBetaSet_eq_validBetaSetUniv_of_support_eq_univ [TopologicalSpace M]
    {Q : Measure M} (hsupp : Q.support = Set.univ) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (lam : ℝ) :
    validBetaSet Q L fDerivInv lam = validBetaSetUniv L fDerivInv lam := by
  ext t
  simp [hsupp]

/-- Optimal Radon–Nikodym density
$\theta \mapsto \dot{f}^{-1}\left(-\frac{\beta + L(\theta)}{\lambda}\right)$
of the ERM-$f$DR solution with respect to $Q$. -/
noncomputable def ermFDROptimalDensity (L : M → ℝ) (fDerivInv : ℝ → ℝ)
    (lam beta : ℝ) (θ : M) : ℝ :=
  fDerivInv (-(beta + L θ) / lam)

omit [MeasurableSpace M] in
/-- Definitional formula for `ermFDROptimalDensity`. -/
theorem ermFDROptimalDensity_def (L : M → ℝ) (fDerivInv : ℝ → ℝ) (lam beta : ℝ) :
    ermFDROptimalDensity L fDerivInv lam beta =
      fun θ ↦ fDerivInv (-(beta + L θ) / lam) := by rfl

omit [MeasurableSpace M] in
/-- Evaluation of `ermFDROptimalDensity` at $\theta$. -/
@[simp, grind =]
theorem ermFDROptimalDensity_apply (L : M → ℝ) (fDerivInv : ℝ → ℝ)
    (lam beta : ℝ) (θ : M) :
    ermFDROptimalDensity L fDerivInv lam beta θ = fDerivInv (-(beta + L θ) / lam) := by rfl

/-- On a hereditarily Lindelöf (e.g. second-countable) topological measurable space, any
$\beta \in \mathcal{B}$ yields a $Q$-almost everywhere strictly positive optimal density. -/
theorem ermFDROptimalDensity_pos_ae_of_mem_validBetaSet
    [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} {L : M → ℝ} {fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam) :
    ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ := by
  filter_upwards [Q.support_mem_ae] with θ hθ using hbeta θ hθ

/-- **Automatic $Q$-integrability of a unit-integral optimal density**: since Mathlib's Bochner
integral returns `0` for non-integrable functions (`integral_undef`), any density whose
$Q$-integral equals `1` is automatically $Q$-integrable. -/
theorem integrable_ermFDROptimalDensity_of_integral_eq_one {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hnorm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1) :
    Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q := by
  by_contra hnot
  rw [integral_undef hnot] at hnorm
  exact zero_ne_one hnorm

/-- Optimal measure $P_{Q, \boldsymbol{z}}^{(f, \lambda)}$ for the ERM-$f$DR problem, defined by
weighting the reference measure $Q$ with the density `ermFDROptimalDensity L fDerivInv lam beta`. -/
noncomputable def ermFDROptimalMeasure (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (lam beta : ℝ) : Measure M :=
  Q.withDensity (fun θ ↦ ENNReal.ofReal (ermFDROptimalDensity L fDerivInv lam beta θ))

/-- Definitional formula for `ermFDROptimalMeasure`. -/
theorem ermFDROptimalMeasure_def (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (lam beta : ℝ) :
    ermFDROptimalMeasure Q L fDerivInv lam beta =
      Q.withDensity (fun θ ↦ ENNReal.ofReal (ermFDROptimalDensity L fDerivInv lam beta θ)) := by
  rfl

/-- The optimal measure `ermFDROptimalMeasure` is always absolutely continuous with respect to the
reference measure $Q$. -/
theorem ermFDROptimalMeasure_absolutelyContinuous (Q : Measure M) (L : M → ℝ)
    (fDerivInv : ℝ → ℝ) (lam beta : ℝ) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ≪ Q :=
  withDensity_absolutelyContinuous Q _

/-- When the optimal density is $Q$-integrable, $Q$-almost everywhere nonnegative, and integrates
to $1$, `ermFDROptimalMeasure` is a probability measure. -/
theorem isProbabilityMeasure_ermFDROptimalMeasure {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hint : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hnonneg : ∀ᵐ θ ∂Q, 0 ≤ ermFDROptimalDensity L fDerivInv lam beta θ)
    (hnorm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1) :
    IsProbabilityMeasure (ermFDROptimalMeasure Q L fDerivInv lam beta) := by
  constructor
  rw [ermFDROptimalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hnorm, ENNReal.ofReal_one]

/-- When the optimal density is $Q$-integrable, $Q$-almost everywhere nonnegative, and integrates
to $1$, `ermFDROptimalMeasure` belongs to $\triangle_Q(\mathcal{M})$. -/
theorem ermFDROptimalMeasure_mem_acProbSimplex {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hint : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hnonneg : ∀ᵐ θ ∂Q, 0 ≤ ermFDROptimalDensity L fDerivInv lam beta θ)
    (hnorm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q :=
  mem_acProbSimplex_iff.mpr
    ⟨isProbabilityMeasure_ermFDROptimalMeasure hint hnonneg hnorm,
      ermFDROptimalMeasure_absolutelyContinuous Q L fDerivInv lam beta⟩

/-- Under $\sigma$-finiteness of $Q$ and measurability of the optimal density, the `ℝ≥0∞`-valued
Radon–Nikodym derivative of `ermFDROptimalMeasure` with respect to $Q$ coincides $Q$-almost
everywhere with `ENNReal.ofReal (ermFDROptimalDensity L fDerivInv lam beta θ)`. -/
theorem rnDeriv_ermFDROptimalMeasure_ae (Q : Measure M) [SigmaFinite Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hmeas : Measurable (ermFDROptimalDensity L fDerivInv lam beta)) :
    (ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q =ᵐ[Q]
      fun θ ↦ ENNReal.ofReal (ermFDROptimalDensity L fDerivInv lam beta θ) :=
  Measure.rnDeriv_withDensity Q (ENNReal.measurable_ofReal.comp hmeas)

/-- Real-valued Radon–Nikodym derivative formula for `ermFDROptimalMeasure`: when the optimal
density is measurable and $Q$-almost everywhere nonnegative,
$\frac{\mathrm{d}P_{Q, \boldsymbol{z}}^{(f, \lambda)}}{\mathrm{d}Q}(\theta) =
\dot{f}^{-1}(-(\beta + L(\theta))/\lambda)$ $Q$-almost everywhere. -/
theorem toReal_rnDeriv_ermFDROptimalMeasure_ae (Q : Measure M) [SigmaFinite Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hmeas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hnonneg : ∀ᵐ θ ∂Q, 0 ≤ ermFDROptimalDensity L fDerivInv lam beta θ) :
    (fun θ ↦ ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
      ermFDROptimalDensity L fDerivInv lam beta := by
  filter_upwards [rnDeriv_ermFDROptimalMeasure_ae Q hmeas, hnonneg] with θ hrn hnn
  rw [hrn, ENNReal.toReal_ofReal hnn]

/-- **Strict supporting-line inequality for strictly convex functions**: if $f$ is strictly convex
on a convex set $S \subseteq \mathbb{R}$ and differentiable at $x \in S$ with derivative $f'$, then
for every $y \in S$ with $y \neq x$,
$f(x) + f' \cdot (y - x) < f(y)$. -/
theorem strictConvexOn_supporting_line_lt_of_hasDerivAt {S : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ S f) {x y f' : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hderiv : HasDerivAt f f' x) (hne : y ≠ x) :
    f x + f' * (y - x) < f y := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsl := hf.slope_lt_of_hasDerivAt hy hx hlt hderiv
    rw [slope_def_field] at hsl
    have hmul := mul_lt_mul_of_pos_right hsl (sub_pos.mpr hlt)
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith
  · have hsl := hf.lt_slope_of_hasDerivAt hx hy hgt hderiv
    rw [slope_def_field] at hsl
    have hmul := mul_lt_mul_of_pos_right hsl (sub_pos.mpr hgt)
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
    linarith

/-- **Supporting-line inequality for strictly convex functions**: if $f$ is strictly convex on
$S \subseteq \mathbb{R}$ and differentiable at $x \in S$ with derivative $f'$, then for every
$y \in S$, $f(x) + f' \cdot (y - x) \le f(y)$. -/
theorem strictConvexOn_supporting_line_of_hasDerivAt {S : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ S f) {x y f' : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hderiv : HasDerivAt f f' x) :
    f x + f' * (y - x) ≤ f y := by
  rcases eq_or_ne y x with rfl | hne
  · simp
  · exact (strictConvexOn_supporting_line_lt_of_hasDerivAt hf hx hy hderiv hne).le

/-- **Equality characterization for the supporting line of a strictly convex function**: if $f$ is
strictly convex on $S \subseteq \mathbb{R}$ and differentiable at $x \in S$ with derivative $f'$,
then for $y \in S$, $f(x) + f' \cdot (y - x) = f(y)$ if and only if $y = x$. -/
theorem strictConvexOn_supporting_line_eq_iff_of_hasDerivAt {S : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ S f) {x y f' : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hderiv : HasDerivAt f f' x) :
    f x + f' * (y - x) = f y ↔ y = x := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; ring⟩
  by_contra hne
  exact (strictConvexOn_supporting_line_lt_of_hasDerivAt hf hx hy hderiv hne).ne heq

private lemma integral_toReal_rnDeriv_eq_one_opt {P Q : Measure M}
    [IsProbabilityMeasure P] [SigmaFinite Q] (hPQ : P ≪ Q) :
    ∫ θ, (P.rnDeriv Q θ).toReal ∂Q = 1 := by
  rw [Measure.integral_toReal_rnDeriv hPQ]
  simp [Measure.real]

private lemma bregman_gap_integrable {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hr_nonneg : ∀ᵐ θ ∂Q, 0 ≤ ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam)
    {P : Measure M} (hP : P ∈ acProbSimplex Q)
    (hLP : Integrable L P)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfP : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q)
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    Integrable (fun θ ↦ lam * (f (P.rnDeriv Q θ).toReal -
      f (ermFDROptimalDensity L fDerivInv lam beta θ) -
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) *
        ((P.rnDeriv Q θ).toReal - ermFDROptimalDensity L fDerivInv lam beta θ))) Q := by
  obtain ⟨hP_prob, hPQ⟩ := mem_acProbSimplex_iff.mp hP
  set Pstar := ermFDROptimalMeasure Q L fDerivInv lam beta
  set rstar := ermFDROptimalDensity L fDerivInv lam beta
  set r := fun θ ↦ (P.rnDeriv Q θ).toReal
  have hPstar_prob : IsProbabilityMeasure Pstar :=
    isProbabilityMeasure_ermFDROptimalMeasure hr_int hr_nonneg hr_norm
  have hPstar_ac : Pstar ≪ Q := ermFDROptimalMeasure_absolutelyContinuous Q L fDerivInv lam beta
  have hrstar_ae : (fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] rstar :=
    toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas hr_nonneg
  have hr_int_P : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hLr_int : Integrable (fun θ ↦ L θ * r θ) Q := by
    have h1 := (integrable_rnDeriv_smul_iff hPQ).mpr hLP
    exact h1.congr (Filter.Eventually.of_forall fun θ ↦ by simp [r, smul_eq_mul, mul_comm])
  have hLrstar_int : Integrable (fun θ ↦ L θ * rstar θ) Q := by
    have h1 := (integrable_rnDeriv_smul_iff hPstar_ac).mpr hLPstar
    refine h1.congr ?_
    filter_upwards [hrstar_ae] with θ hθ
    dsimp at hθ ⊢
    rw [hθ, mul_comm]
  have hf_rstar_int : Integrable (fun θ ↦ f (rstar θ)) Q :=
    hfPstar.congr (hrstar_ae.mono fun θ hθ ↦ by dsimp at hθ ⊢; rw [hθ])
  have hpt : (fun θ ↦ lam * (f (r θ) - f (rstar θ) -
        fDeriv (rstar θ) * (r θ - rstar θ))) =ᵐ[Q]
      fun θ ↦ (L θ * r θ + lam * f (r θ)) - (L θ * rstar θ + lam * f (rstar θ)) +
        beta * (r θ - rstar θ) := by
    filter_upwards [hfDeriv_eq] with θ hfd
    rw [hfd]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp [hlam_ne]
    ring
  exact (((hLr_int.add (hfP.const_mul lam)).sub
    (hLrstar_int.add (hf_rstar_int.const_mul lam))).add
      ((hr_int_P.sub hr_int).const_mul beta)).congr hpt.symm

/-- **Exact Bregman-divergence integral decomposition of the ERM-$f$DR objective**: for any
candidate probability measure $P \in \triangle_Q(\mathcal{M})$ and the optimal measure
$P^\star = P_{Q, \boldsymbol{z}}^{(f, \lambda)}$, the objective difference between $P$ and
$P^\star$ is equal to $\lambda$ times the $Q$-integral of the pointwise Bregman gap
$f(r(\theta)) - f(r^\star(\theta)) - \dot{f}(r^\star(\theta))(r(\theta) - r^\star(\theta))$. -/
theorem ermFDRObjective_sub_optimal_eq_integral {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hr_nonneg : ∀ᵐ θ ∂Q, 0 ≤ ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam)
    {P : Measure M} (hP : P ∈ acProbSimplex Q)
    (hLP : Integrable L P)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfP : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q)
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    ermFDRObjective L f Q lam P -
        ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) =
      ∫ θ, lam * (f (P.rnDeriv Q θ).toReal -
        f (ermFDROptimalDensity L fDerivInv lam beta θ) -
        fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) *
          ((P.rnDeriv Q θ).toReal - ermFDROptimalDensity L fDerivInv lam beta θ)) ∂Q := by
  obtain ⟨hP_prob, hPQ⟩ := mem_acProbSimplex_iff.mp hP
  set Pstar := ermFDROptimalMeasure Q L fDerivInv lam beta
  set rstar := ermFDROptimalDensity L fDerivInv lam beta
  set r := fun θ ↦ (P.rnDeriv Q θ).toReal
  have hPstar_prob : IsProbabilityMeasure Pstar :=
    isProbabilityMeasure_ermFDROptimalMeasure hr_int hr_nonneg hr_norm
  have hPstar_ac : Pstar ≪ Q := ermFDROptimalMeasure_absolutelyContinuous Q L fDerivInv lam beta
  have hrstar_ae : (fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] rstar :=
    toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas hr_nonneg
  have hr_int_P : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hr_norm_P : ∫ θ, r θ ∂Q = 1 := integral_toReal_rnDeriv_eq_one_opt hPQ
  have hLr_int : Integrable (fun θ ↦ L θ * r θ) Q := by
    have h1 := (integrable_rnDeriv_smul_iff hPQ).mpr hLP
    exact h1.congr (Filter.Eventually.of_forall fun θ ↦ by simp [r, smul_eq_mul, mul_comm])
  have hLrstar_int : Integrable (fun θ ↦ L θ * rstar θ) Q := by
    have h1 := (integrable_rnDeriv_smul_iff hPstar_ac).mpr hLPstar
    refine h1.congr ?_
    filter_upwards [hrstar_ae] with θ hθ
    dsimp at hθ ⊢
    rw [hθ, mul_comm]
  have hf_rstar_int : Integrable (fun θ ↦ f (rstar θ)) Q :=
    hfPstar.congr (hrstar_ae.mono fun θ hθ ↦ by dsimp at hθ ⊢; rw [hθ])
  have hf_Pstar_eq : fDivergence f Pstar Q = ∫ θ, f (rstar θ) ∂Q := by
    rw [fDivergence_apply]
    exact integral_congr_ae (hrstar_ae.mono fun θ hθ ↦ by dsimp at hθ ⊢; rw [hθ])
  have hR_P_eq : expectedEmpiricalRisk L P = ∫ θ, L θ * r θ ∂Q :=
    expectedEmpiricalRisk_rnDeriv L hPQ
  have hR_Pstar_eq : expectedEmpiricalRisk L Pstar = ∫ θ, L θ * rstar θ ∂Q := by
    rw [expectedEmpiricalRisk_rnDeriv L hPstar_ac]
    exact integral_congr_ae (hrstar_ae.mono fun θ hθ ↦ by dsimp at hθ ⊢; rw [hθ])
  have hpt : (fun θ ↦ lam * (f (r θ) - f (rstar θ) -
        fDeriv (rstar θ) * (r θ - rstar θ))) =ᵐ[Q]
      fun θ ↦ (L θ * r θ + lam * f (r θ)) - (L θ * rstar θ + lam * f (rstar θ)) +
        beta * (r θ - rstar θ) := by
    filter_upwards [hfDeriv_eq] with θ hfd
    rw [hfd]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp [hlam_ne]
    ring
  have h1_int : Integrable (fun θ ↦ L θ * r θ + lam * f (r θ)) Q :=
    hLr_int.add (hfP.const_mul lam)
  have h2_int : Integrable (fun θ ↦ L θ * rstar θ + lam * f (rstar θ)) Q :=
    hLrstar_int.add (hf_rstar_int.const_mul lam)
  have h12_int : Integrable
      (fun θ ↦ (L θ * r θ + lam * f (r θ)) - (L θ * rstar θ + lam * f (rstar θ))) Q :=
    h1_int.sub h2_int
  have h3_int : Integrable (fun θ ↦ beta * (r θ - rstar θ)) Q :=
    (hr_int_P.sub hr_int).const_mul beta
  have hI1 : ∫ θ, (L θ * r θ + lam * f (r θ)) ∂Q =
      expectedEmpiricalRisk L P + lam * fDivergence f P Q := by
    rw [integral_add hLr_int (hfP.const_mul lam), integral_const_mul, hR_P_eq, fDivergence_apply]
  have hI2 : ∫ θ, (L θ * rstar θ + lam * f (rstar θ)) ∂Q =
      expectedEmpiricalRisk L Pstar + lam * fDivergence f Pstar Q := by
    rw [integral_add hLrstar_int (hf_rstar_int.const_mul lam), integral_const_mul,
      hR_Pstar_eq, hf_Pstar_eq]
  have hI3 : ∫ θ, beta * (r θ - rstar θ) ∂Q = 0 := by
    rw [integral_const_mul, integral_sub hr_int_P hr_int, hr_norm_P, hr_norm, sub_self, mul_zero]
  have hI12 : ∫ θ, ((L θ * r θ + lam * f (r θ)) - (L θ * rstar θ + lam * f (rstar θ))) ∂Q =
      ermFDRObjective L f Q lam P - ermFDRObjective L f Q lam Pstar := by
    rw [integral_sub h1_int h2_int, hI1, hI2, ermFDRObjective_apply, ermFDRObjective_apply]
  rw [integral_congr_ae hpt, integral_add h12_int h3_int, hI12, hI3, add_zero]

/-- **Global optimality inequality for the ERM-$f$DR problem**: when $f$ is strictly convex on a
convex domain $S \subseteq \mathbb{R}$ containing the values of $r^\star$ and
$\frac{\mathrm{d}P}{\mathrm{d}Q}$ $Q$-almost everywhere, the measure
$P^\star = P_{Q, \boldsymbol{z}}^{(f, \lambda)}$ minimizes the ERM-$f$DR objective over
$\triangle_Q(\mathcal{M})$. -/
theorem ermFDRObjective_le {Q : Measure M} [IsProbabilityMeasure Q]
    {S : Set ℝ} {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ S f)
    (hderiv : ∀ x ∈ S, 0 < x → HasDerivAt f (fDeriv x) x)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_mem : ∀ᵐ θ ∂Q, ermFDROptimalDensity L fDerivInv lam beta θ ∈ S)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam)
    {P : Measure M} (hP : P ∈ acProbSimplex Q)
    (hP_mem : ∀ᵐ θ ∂Q, (P.rnDeriv Q θ).toReal ∈ S)
    (hLP : Integrable L P)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfP : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q)
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
      ermFDRObjective L f Q lam P := by
  rw [← sub_nonneg,
    ermFDRObjective_sub_optimal_eq_integral hlam hr_meas hr_int
      (hr_pos.mono fun _ h ↦ h.le) hr_norm hfDeriv_eq hP hLP hLPstar hfP hfPstar]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hr_pos, hr_mem, hP_mem] with θ hpos hrS hPS
  refine mul_nonneg hlam.le ?_
  have hsup := strictConvexOn_supporting_line_of_hasDerivAt hf_strict hrS hPS
    (hderiv _ hrS hpos)
  linarith

/-- **Uniqueness characterization for the ERM-$f$DR minimizer**: when $f$ is strictly convex on a
convex domain $S \subseteq \mathbb{R}$, a probability measure $P \in \triangle_Q(\mathcal{M})$
achieves the optimal ERM-$f$DR objective value if and only if
$P = P_{Q, \boldsymbol{z}}^{(f, \lambda)}$. -/
theorem ermFDRObjective_eq_iff {Q : Measure M} [IsProbabilityMeasure Q]
    {S : Set ℝ} {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ S f)
    (hderiv : ∀ x ∈ S, 0 < x → HasDerivAt f (fDeriv x) x)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_mem : ∀ᵐ θ ∂Q, ermFDROptimalDensity L fDerivInv lam beta θ ∈ S)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam)
    {P : Measure M} (hP : P ∈ acProbSimplex Q)
    (hP_mem : ∀ᵐ θ ∂Q, (P.rnDeriv Q θ).toReal ∈ S)
    (hLP : Integrable L P)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfP : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q)
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    ermFDRObjective L f Q lam P =
        ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
      P = ermFDROptimalMeasure Q L fDerivInv lam beta := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  set rstar := ermFDROptimalDensity L fDerivInv lam beta
  set r := fun θ ↦ (P.rnDeriv Q θ).toReal
  set Δ := fun θ ↦ lam * (f (r θ) - f (rstar θ) -
    fDeriv (rstar θ) * (r θ - rstar θ))
  have hr_nonneg : ∀ᵐ θ ∂Q, 0 ≤ rstar θ := hr_pos.mono fun _ h ↦ h.le
  have hΔ_int : Integrable Δ Q :=
    bregman_gap_integrable hlam hr_meas hr_int hr_nonneg hr_norm hfDeriv_eq hP
      hLP hLPstar hfP hfPstar
  have hΔ_nonneg : 0 ≤ᵐ[Q] Δ := by
    filter_upwards [hr_pos, hr_mem, hP_mem] with θ hpos hrS hPS
    dsimp [Δ]
    refine mul_nonneg hlam.le ?_
    have hsup := strictConvexOn_supporting_line_of_hasDerivAt hf_strict hrS hPS
      (hderiv _ hrS hpos)
    linarith
  have hΔ_int_zero : ∫ θ, Δ θ ∂Q = 0 := by
    rw [← ermFDRObjective_sub_optimal_eq_integral hlam hr_meas hr_int hr_nonneg hr_norm
      hfDeriv_eq hP hLP hLPstar hfP hfPstar, heq, sub_self]
  have hΔ_zero_ae : Δ =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hΔ_nonneg hΔ_int).mp hΔ_int_zero
  obtain ⟨hP_prob, hPQ⟩ := mem_acProbSimplex_iff.mp hP
  have hr_eq_ae : (fun θ ↦ P.rnDeriv Q θ) =ᵐ[Q]
      fun θ ↦ ENNReal.ofReal (rstar θ) := by
    filter_upwards [hΔ_zero_ae, hr_pos, hr_mem, hP_mem, P.rnDeriv_ne_top Q] with
      θ hΔ0 hpos hrS hPS hne_top
    dsimp [Δ] at hΔ0
    have hsub0 : f (r θ) - f (rstar θ) - fDeriv (rstar θ) * (r θ - rstar θ) = 0 := by
      rcases mul_eq_zero.mp hΔ0 with hlam0 | h0
      · exact absurd hlam0 hlam.ne'
      · exact h0
    have hsup_eq : f (rstar θ) + fDeriv (rstar θ) * (r θ - rstar θ) = f (r θ) := by linarith
    have hr_eq : r θ = rstar θ :=
      (strictConvexOn_supporting_line_eq_iff_of_hasDerivAt hf_strict hrS hPS
        (hderiv _ hrS hpos)).mp hsup_eq
    rw [← hr_eq, ENNReal.ofReal_toReal hne_top]
  rw [← Measure.withDensity_rnDeriv_eq P Q hPQ, ermFDROptimalMeasure_def]
  exact withDensity_congr_ae hr_eq_ae

/-- **Strict global optimality for the ERM-$f$DR minimizer**: for every
$P \in \triangle_Q(\mathcal{M})$ with $P \neq P_{Q, \boldsymbol{z}}^{(f, \lambda)}$, the ERM-$f$DR
objective at $P_{Q, \boldsymbol{z}}^{(f, \lambda)}$ is strictly smaller than at $P$. -/
theorem ermFDRObjective_lt_of_ne {Q : Measure M} [IsProbabilityMeasure Q]
    {S : Set ℝ} {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ S f)
    (hderiv : ∀ x ∈ S, 0 < x → HasDerivAt f (fDeriv x) x)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_mem : ∀ᵐ θ ∂Q, ermFDROptimalDensity L fDerivInv lam beta θ ∈ S)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam)
    {P : Measure M} (hP : P ∈ acProbSimplex Q)
    (hP_mem : ∀ᵐ θ ∂Q, (P.rnDeriv Q θ).toReal ∈ S)
    (hLP : Integrable L P)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfP : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q)
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q)
    (hne : P ≠ ermFDROptimalMeasure Q L fDerivInv lam beta) :
    ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) <
      ermFDRObjective L f Q lam P :=
  lt_of_le_of_ne
    (ermFDRObjective_le hlam hf_strict hderiv hr_meas hr_int hr_pos hr_mem hr_norm hfDeriv_eq
      hP hP_mem hLP hLPstar hfP hfPstar)
    (fun heq ↦ hne ((ermFDRObjective_eq_iff hlam hf_strict hderiv hr_meas hr_int hr_pos hr_mem
      hr_norm hfDeriv_eq hP hP_mem hLP hLPstar hfP hfPstar).mp heq.symm))

/-- **Unique solution to the ERM-$f$DR problem for $f$ strictly convex on $[0, \infty)$**:
if $f$ is strictly convex on $[0, \infty)$ and differentiable on $(0, \infty)$, and $\beta$
satisfies the positivity and unit-integral normalization conditions, then
$P^\star = P_{Q, \boldsymbol{z}}^{(f, \lambda)} \in \triangle_Q(\mathcal{M})$ has Radon–Nikodym
derivative
$\frac{\mathrm{d}P^\star}{\mathrm{d}Q}(\theta) = \dot{f}^{-1}(-(\beta + L(\theta))/\lambda)$
$Q$-almost everywhere and is the unique global minimizer of the ERM-$f$DR objective over
$\triangle_Q(\mathcal{M})$. -/
theorem ermFDROptimalMeasure_isUniqueMinimizer {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam beta) ∧
      (∀ P ∈ acProbSimplex Q,
        Integrable L P → Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
          ermFDRObjective L f Q lam P ∧
        (ermFDRObjective L f Q lam P =
          ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L fDerivInv lam beta)) := by
  have hr_nonneg : ∀ᵐ θ ∂Q, 0 ≤ ermFDROptimalDensity L fDerivInv lam beta θ :=
    hr_pos.mono fun _ h ↦ h.le
  refine ⟨ermFDROptimalMeasure_mem_acProbSimplex hr_int hr_nonneg hr_norm,
    toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas hr_nonneg, fun P hP hLP hfP ↦ ?_⟩
  have hP_mem : ∀ᵐ θ ∂Q, (P.rnDeriv Q θ).toReal ∈ Set.Ici (0 : ℝ) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  exact ⟨ermFDRObjective_le hlam hf_strict (fun x _ hx ↦ hderiv x hx) hr_meas hr_int hr_pos
      hr_nonneg hr_norm hfDeriv_eq hP hP_mem hLP hLPstar hfP hfPstar,
    ermFDRObjective_eq_iff hlam hf_strict (fun x _ hx ↦ hderiv x hx) hr_meas hr_int hr_pos
      hr_nonneg hr_norm hfDeriv_eq hP hP_mem hLP hLPstar hfP hfPstar⟩

/-- **Unique solution to the ERM-$f$DR problem for $f$ strictly convex on $(0, \infty)$**:
variant of `ermFDROptimalMeasure_isUniqueMinimizer` requiring strict convexity only on the open
ray $(0, \infty)$ (applicable directly to singular generators at $0$ such as Reverse KL
$f(x) = -\log x$), proving unique optimality over all $P \in \triangle_Q(\mathcal{M})$ with
$Q$-almost everywhere positive Radon–Nikodym derivative. -/
theorem ermFDROptimalMeasure_isUniqueMinimizer_Ioi {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam beta) ∧
      (∀ P ∈ acProbSimplex Q,
        (∀ᵐ θ ∂Q, 0 < (P.rnDeriv Q θ).toReal) →
        Integrable L P → Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
          ermFDRObjective L f Q lam P ∧
        (ermFDRObjective L f Q lam P =
          ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L fDerivInv lam beta)) := by
  have hr_nonneg : ∀ᵐ θ ∂Q, 0 ≤ ermFDROptimalDensity L fDerivInv lam beta θ :=
    hr_pos.mono fun _ h ↦ h.le
  refine ⟨ermFDROptimalMeasure_mem_acProbSimplex hr_int hr_nonneg hr_norm,
    toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas hr_nonneg, fun P hP hP_pos hLP hfP ↦ ?_⟩
  exact ⟨ermFDRObjective_le hlam hf_strict (fun x _ hx ↦ hderiv x hx) hr_meas hr_int hr_pos
      hr_pos hr_norm hfDeriv_eq hP hP_pos hLP hLPstar hfP hfPstar,
    ermFDRObjective_eq_iff hlam hf_strict (fun x _ hx ↦ hderiv x hx) hr_meas hr_int hr_pos
      hr_pos hr_norm hfDeriv_eq hP hP_pos hLP hLPstar hfP hfPstar⟩

/-- **Unconditional `EReal` unique minimizer for right-continuous generators**: if $f$ is strictly
convex on $[0, \infty)$, $f(1) = 0$, $f(t) \to f(0)$ as $t \downarrow 0$, and differentiable on
$(0, \infty)$, then $P^\star = P_{Q, \boldsymbol{z}}^{(f, \lambda)}$ uniquely minimizes the
extended-real objective `ermFDRObjectiveFDiv` over **all** $P \in \triangle_Q(\mathcal{M})$ with
`Integrable L P`, requiring neither $Q$-a.e. positivity of $\frac{\mathrm{d}P}{\mathrm{d}Q}$ nor
$a priori$ $Q$-integrability of $f \circ \frac{\mathrm{d}P}{\mathrm{d}Q}$. -/
theorem ermFDROptimalMeasure_fDiv_isUniqueMinimizer {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    let Pstar := ermFDROptimalMeasure Q L fDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ermFDRObjectiveFDiv L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L f Q lam Pstar ≤ ermFDRObjectiveFDiv L f Q lam P ∧
        (ermFDRObjectiveFDiv L f Q lam P = ermFDRObjectiveFDiv L f Q lam Pstar ↔ P = Pstar)) := by
  intro Pstar
  obtain ⟨hPstar_mem, _, hmin⟩ := ermFDROptimalMeasure_isUniqueMinimizer hlam hf_strict hderiv
    hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f :=
    hf_strict.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  obtain ⟨hPstar_prob, hPstar_ac⟩ := mem_acProbSimplex_iff.mp hPstar_mem
  have hPstar_eq : ermFDRObjectiveFDiv L f Q lam Pstar =
      (ermFDRObjective L f Q lam Pstar : EReal) :=
    ermFDRObjectiveFDiv_eq_of_fDivergence lam
      (fDivergence_nonneg_of_tendsto_zero hPstar_ac hf_cvx hf1 hcont0 hfPstar)
      (ofReal_fDivergence_eq_fDiv_of_tendsto_zero hPstar_ac hf_cvx hf1 hcont0 hfPstar)
  refine ⟨hPstar_mem, hPstar_eq, fun P hP hLP ↦ ?_⟩
  by_cases hfin : InformationTheory.fDiv f P Q = ⊤
  · have hP_top : ermFDRObjectiveFDiv L f Q lam P = ⊤ := by
      rw [ermFDRObjectiveFDiv_apply, hfin, EReal.coe_ennreal_top,
        EReal.coe_mul_top_of_pos hlam, EReal.coe_add_top]
    rw [hP_top, hPstar_eq]
    refine ⟨le_top, ⟨fun htop ↦ absurd htop.symm (EReal.coe_ne_top _), fun hEq ↦ ?_⟩⟩
    subst hEq
    exact absurd hP_top (hPstar_eq ▸ EReal.coe_ne_top _)
  · obtain ⟨hP_prob, hP_ac⟩ := mem_acProbSimplex_iff.mp hP
    have hfP : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q :=
      integrable_comp_rnDeriv_of_fDiv_ne_top hP_ac hf_cvx hf1 (Or.inr hcont0) hfin
    have hP_eq : ermFDRObjectiveFDiv L f Q lam P = (ermFDRObjective L f Q lam P : EReal) :=
      ermFDRObjectiveFDiv_eq_of_fDivergence lam
        (fDivergence_nonneg_of_tendsto_zero hP_ac hf_cvx hf1 hcont0 hfP)
        (ofReal_fDivergence_eq_fDiv_of_tendsto_zero hP_ac hf_cvx hf1 hcont0 hfP)
    obtain ⟨hle, heq⟩ := hmin P hP hLP hfP
    rw [hPstar_eq, hP_eq, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
    exact ⟨hle, heq⟩

/-- **Unconditional `EReal` unique minimizer for boundary-infinite generators**: if $f$ is strictly
convex on $(0, \infty)$ with $f(1) = 0$, differentiable on $(0, \infty)$, and satisfies
`InformationTheory.fDivAtZero f = ⊤` (e.g. Reverse KL or Jeffrey's divergence), then
$P^\star = P_{Q, \boldsymbol{z}}^{(f, \lambda)}$ uniquely minimizes `ermFDRObjectiveFDiv` over
**all** $P \in \triangle_Q(\mathcal{M})$ with `Integrable L P`, without assuming
$\frac{\mathrm{d}P}{\mathrm{d}Q} > 0$ $Q$-a.e. or $Q$-integrability of
$f \circ \frac{\mathrm{d}P}{\mathrm{d}Q}$. -/
theorem ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf0 : InformationTheory.fDivAtZero f = ⊤)
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    let Pstar := ermFDROptimalMeasure Q L fDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ermFDRObjectiveFDiv L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L f Q lam Pstar ≤ ermFDRObjectiveFDiv L f Q lam P ∧
        (ermFDRObjectiveFDiv L f Q lam P = ermFDRObjectiveFDiv L f Q lam Pstar ↔ P = Pstar)) := by
  intro Pstar
  obtain ⟨hPstar_mem, hPstar_rn, hmin⟩ := ermFDROptimalMeasure_isUniqueMinimizer_Ioi hlam hf_strict
    hderiv hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar
  obtain ⟨hPstar_prob, hPstar_ac⟩ := mem_acProbSimplex_iff.mp hPstar_mem
  have hPstar_pos : ∀ᵐ θ ∂Q, 0 < (Pstar.rnDeriv Q θ).toReal := by
    filter_upwards [hPstar_rn, hr_pos] with θ hrn hpos; rwa [hrn]
  have hPstar_eq : ermFDRObjectiveFDiv L f Q lam Pstar =
      (ermFDRObjective L f Q lam Pstar : EReal) :=
    ermFDRObjectiveFDiv_eq_of_fDivergence lam
      (fDivergence_nonneg_of_pos_ae hPstar_ac hf_strict.convexOn hf1 hPstar_pos hfPstar)
      (ofReal_fDivergence_eq_fDiv hPstar_ac hf_strict.convexOn hf1 hPstar_pos hfPstar)
  refine ⟨hPstar_mem, hPstar_eq, fun P hP hLP ↦ ?_⟩
  by_cases hfin : InformationTheory.fDiv f P Q = ⊤
  · have hP_top : ermFDRObjectiveFDiv L f Q lam P = ⊤ := by
      rw [ermFDRObjectiveFDiv_apply, hfin, EReal.coe_ennreal_top,
        EReal.coe_mul_top_of_pos hlam, EReal.coe_add_top]
    rw [hP_top, hPstar_eq]
    refine ⟨le_top, ⟨fun htop ↦ absurd htop.symm (EReal.coe_ne_top _), fun hEq ↦ ?_⟩⟩
    subst hEq
    exact absurd hP_top (hPstar_eq ▸ EReal.coe_ne_top _)
  · obtain ⟨hP_prob, hP_ac⟩ := mem_acProbSimplex_iff.mp hP
    have hP_pos : ∀ᵐ θ ∂Q, 0 < (P.rnDeriv Q θ).toReal :=
      ae_rnDeriv_pos_of_fDiv_ne_top hP_ac hf_strict.convexOn hf1 hf0 hfin
    have hfP : Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q :=
      integrable_comp_rnDeriv_of_fDiv_ne_top hP_ac hf_strict.convexOn hf1 (Or.inl hP_pos) hfin
    have hP_eq : ermFDRObjectiveFDiv L f Q lam P = (ermFDRObjective L f Q lam P : EReal) :=
      ermFDRObjectiveFDiv_eq_of_fDivergence lam
        (fDivergence_nonneg_of_pos_ae hP_ac hf_strict.convexOn hf1 hP_pos hfP)
        (ofReal_fDivergence_eq_fDiv hP_ac hf_strict.convexOn hf1 hP_pos hfP)
    obtain ⟨hle, heq⟩ := hmin P hP hP_pos hLP hfP
    rw [hPstar_eq, hP_eq, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
    exact ⟨hle, heq⟩

private lemma not_lt_of_integral_ermFDROptimalDensity_eq {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {lam b₁ b₂ : ℝ}
    (hlam : 0 < lam) (hmono : StrictMono fDerivInv)
    (hint₁ : Integrable (ermFDROptimalDensity L fDerivInv lam b₁) Q)
    (hint₂ : Integrable (ermFDROptimalDensity L fDerivInv lam b₂) Q)
    (hnorm : ∫ θ, ermFDROptimalDensity L fDerivInv lam b₁ θ ∂Q =
      ∫ θ, ermFDROptimalDensity L fDerivInv lam b₂ θ ∂Q) :
    ¬ b₁ < b₂ := by
  intro hlt
  have hsub_pos : ∀ θ, 0 < ermFDROptimalDensity L fDerivInv lam b₁ θ -
      ermFDROptimalDensity L fDerivInv lam b₂ θ := fun θ ↦
    sub_pos.mpr (hmono (div_lt_div_of_pos_right (by linarith) hlam))
  have hint_zero : ∫ θ, (ermFDROptimalDensity L fDerivInv lam b₁ θ -
      ermFDROptimalDensity L fDerivInv lam b₂ θ) ∂Q = 0 := by
    rw [integral_sub hint₁ hint₂, hnorm, sub_self]
  have hae_zero : (fun θ ↦ ermFDROptimalDensity L fDerivInv lam b₁ θ -
      ermFDROptimalDensity L fDerivInv lam b₂ θ) =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ (hsub_pos θ).le)
      (hint₁.sub hint₂)).mp hint_zero
  have hfalse : ∀ᵐ θ ∂Q, False := hae_zero.mono fun θ h0 ↦ (hsub_pos θ).ne' h0
  rw [eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
  exact IsProbabilityMeasure.ne_zero Q hfalse

/-- **Uniqueness of the normalization multiplier $\beta$**: when $\dot{f}^{-1}$ is strictly
increasing on $\mathbb{R}$ and $\lambda > 0$, at most one $\beta \in \mathbb{R}$ satisfies the
normalization equation
$\int \dot{f}^{-1}(-(\beta + L(\theta))/\lambda)\,\mathrm{d}Q(\theta) = 1$. -/
theorem unique_beta_of_integral_eq_one {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {lam beta₁ beta₂ : ℝ}
    (hlam : 0 < lam) (hmono : StrictMono fDerivInv)
    (hint₁ : Integrable (ermFDROptimalDensity L fDerivInv lam beta₁) Q)
    (hint₂ : Integrable (ermFDROptimalDensity L fDerivInv lam beta₂) Q)
    (hnorm₁ : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta₁ θ ∂Q = 1)
    (hnorm₂ : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta₂ θ ∂Q = 1) :
    beta₁ = beta₂ := by
  rcases lt_trichotomy beta₁ beta₂ with hlt | rfl | hgt
  · exact absurd hlt (not_lt_of_integral_ermFDROptimalDensity_eq hlam hmono hint₁ hint₂
      (hnorm₁.trans hnorm₂.symm))
  · rfl
  · exact absurd hgt (not_lt_of_integral_ermFDROptimalDensity_eq hlam hmono hint₂ hint₁
      (hnorm₂.trans hnorm₁.symm))

end Papers.arxiv_2402_00501
