module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Hui Lan, Vasilis Syrgkanis,
   Mengdi Wang, Masatoshi Uehara, "Regularized DeepIV with Model Selection", arXiv:2403.04236
   (v1), https://arxiv.org/abs/2403.04236v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Spectral.TikhonovSource
public import PaperLib.Probability.EmpiricalProcess.StarHull

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Preliminaries and Problem Formulation for Regularized DeepIV

Canonical measure-theoretic and Hilbert-space formulation of the nonparametric instrumental
variable (NPIV) regression problem $\mathcal{T} h = r_0$, $r_0 = \mathbb{E}[Y \mid Z]$, from
Sections 3–9 and Appendices B–H of Li, Lan, Syrgkanis, Wang, and Uehara (`arXiv:2403.04236v1`).

## Main declarations

- **Conditional densities & induced joint/marginal laws**:
  `IsCondDensity`, `jointXZMeasure`, `marginalXMeasure`, `isProbabilityMeasure_jointXZMeasure`,
  `jointXZMeasure_map_snd`, `integral_jointXZMeasure`, `isProbabilityMeasure_marginalXMeasure`,
  `integral_marginalXMeasure`, `l2Norm_marginalXMeasure_sq`, `toLpX`.
- **Conditional expectation operators & least-norm NPIV solution**:
  `condExpFn`, `condExpOp`, `norm_condExpOp_le_one`, `condExpOp_toLp`,
  `norm_sq_condExpOp_toLp`, `condExpY`, `inner_condExpY`, `integral_sq_sub_condExp_eq`,
  `HasNPIVSolution`, `leastNormNPIV`, `apply_leastNormNPIV`, `norm_leastNormNPIV_le`,
  `leastNormNPIV_unique`.
- **Tikhonov risks, estimators, model selection & structural assumptions**:
  `popTikhonovRisk`, `popTikhonovRisk_sub_eq_tikhonovResidualObj_sub`, `empTikhonovRisk`,
  `IsEmpTikhonovMinimizer`, `IsEmpIterTikhonovSeq`, `empNegLogLik`, `IsConditionalMLE`,
  `empChi2MLERisk`, `IsChi2MLE`, `IsSimplexWeights`, `convexComboFn`, `IsBestERM`,
  `IsConvexERM`, `IsGammaSmooth`, `IsStronglyConvexLossAt`.
- **Auxiliary algebraic root bound (Lemma 32)**:
  `le_three_mul_max_of_sq_le_add_rpow`.

## Source correspondence

Corresponds to `Sections/{pre,method,appdx}.tex`:
- Section 3: `condExpOp`, `IsSimplexWeights`, `convexComboFn`, and
  `PaperLib` `InformationTheory.sqHellingerIntegral`, `ProbabilityTheory.starHull`,
  `ProbabilityTheory.symmStarHull`, `ProbabilityTheory.IsCriticalRadius`.
- Section 4 (Assumption 1): `condExpY`, `HasNPIVSolution`, `leastNormNPIV`.
- Section 5 (Algorithm 1, Equations 3–5) & Section 6 (Remark 11, Equation 8): `popTikhonovRisk`,
  `empNegLogLik`, `IsConditionalMLE`, `empTikhonovRisk`, `IsEmpTikhonovMinimizer`,
  `empChi2MLERisk`, `IsChi2MLE`.
- Section 8 (Algorithm 2): `IsBestERM`, `IsConvexERM`.
- Section 9 (Algorithm 3): `IsEmpIterTikhonovSeq`.
- Appendices B, G, and H: `IsGammaSmooth`, `IsStronglyConvexLossAt`,
  `le_three_mul_max_of_sq_le_add_rpow`.

## Formalization notes

Foundational definitions module; source discrepancies and sharp repairs are documented in
`Papers/arxiv_2403_04236/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2403_04236/Errata.lean`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_04236

/-! ### 1. Conditional Densities and Induced Probability Measures -/

section ConditionalDensities

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- A real-valued function `g : 𝒳 → 𝒵 → ℝ` is a conditional probability density with respect
to `μX` if `(x, z) ↦ g x z` is jointly measurable, `g x z ≥ 0`, and `∫ x, g x z ∂μX = 1`
for every `z : 𝒵`. -/
@[expose] def IsCondDensity (μX : Measure 𝒳) (g : 𝒳 → 𝒵 → ℝ) : Prop :=
  Measurable (Function.uncurry g) ∧ (∀ x z, 0 ≤ g x z) ∧ (∀ z, ∫ x, g x z ∂μX = 1)

/-- Definitional expansion of `IsCondDensity`. -/
theorem isCondDensity_def (μX : Measure 𝒳) (g : 𝒳 → 𝒵 → ℝ) :
    IsCondDensity μX g =
      (Measurable (Function.uncurry g) ∧ (∀ x z, 0 ≤ g x z) ∧ (∀ z, ∫ x, g x z ∂μX = 1)) :=
  rfl

/-- Characterization of `IsCondDensity`. -/
@[grind =]
theorem isCondDensity_iff {μX : Measure 𝒳} {g : 𝒳 → 𝒵 → ℝ} :
    IsCondDensity μX g ↔
      Measurable (Function.uncurry g) ∧ (∀ x z, 0 ≤ g x z) ∧ (∀ z, ∫ x, g x z ∂μX = 1) :=
  Iff.rfl

theorem IsCondDensity.measurable {μX : Measure 𝒳} {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g) :
    Measurable (Function.uncurry g) :=
  hg.1

theorem IsCondDensity.nonneg {μX : Measure 𝒳} {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g)
    (x : 𝒳) (z : 𝒵) : 0 ≤ g x z :=
  hg.2.1 x z

theorem IsCondDensity.integral_eq_one {μX : Measure 𝒳} {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g)
    (z : 𝒵) : ∫ x, g x z ∂μX = 1 :=
  hg.2.2 z

theorem IsCondDensity.integrable {μX : Measure 𝒳} {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g)
    (z : 𝒵) : Integrable (fun x ↦ g x z) μX :=
  integrable_of_integral_eq_one (hg.integral_eq_one z)

/-- The joint distribution of `(X, Z)` induced by marginal `PZ` on `𝒵` and conditional density
`g₀(x | z)` with respect to `μX`. -/
def jointXZMeasure (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ : 𝒳 → 𝒵 → ℝ) : Measure (𝒳 × 𝒵) :=
  (μX.prod PZ).withDensity (fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g₀ p.1 p.2))

/-- Definitional formula for `jointXZMeasure`. -/
theorem jointXZMeasure_def (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ : 𝒳 → 𝒵 → ℝ) :
    jointXZMeasure μX PZ g₀ =
      (μX.prod PZ).withDensity (fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g₀ p.1 p.2)) := by
  rfl

/-- `jointXZMeasure μX PZ g₀` is a probability measure whenever `PZ` is a probability measure
and `g₀` is a conditional density with respect to `μX`. -/
theorem isProbabilityMeasure_jointXZMeasure (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) :
    IsProbabilityMeasure (jointXZMeasure μX PZ g₀) := by
  refine ⟨?_⟩
  rw [jointXZMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hmeas : Measurable (fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g₀ p.1 p.2)) :=
    hg₀.measurable.ennreal_ofReal
  rw [lintegral_prod_symm _ hmeas.aemeasurable]
  have hfib : ∀ z : 𝒵, ∫⁻ x : 𝒳, ENNReal.ofReal (g₀ x z) ∂μX = 1 := fun z ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hg₀.integrable z) (ae_of_all μX (hg₀.nonneg · z)),
      hg₀.integral_eq_one z, ENNReal.ofReal_one]
  rw [lintegral_congr fun z ↦ hfib z, lintegral_one, measure_univ]

/-- The second marginal of `jointXZMeasure μX PZ g₀` is `PZ`. -/
theorem jointXZMeasure_map_snd (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) :
    (jointXZMeasure μX PZ g₀).map Prod.snd = PZ := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, jointXZMeasure_def,
    withDensity_apply _ (measurable_snd hs), ← lintegral_indicator (measurable_snd hs)]
  have hmeas : Measurable ((Prod.snd ⁻¹' s).indicator
      (fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g₀ p.1 p.2))) :=
    hg₀.measurable.ennreal_ofReal.indicator (measurable_snd hs)
  rw [lintegral_prod_symm _ hmeas.aemeasurable]
  have hfib : ∀ z : 𝒵,
      (∫⁻ x : 𝒳, (Prod.snd ⁻¹' s).indicator (fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g₀ p.1 p.2)) (x, z)
        ∂μX) = s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := fun z ↦ by
    by_cases hz : z ∈ s
    · have hind : (fun x : 𝒳 ↦
          (Prod.snd ⁻¹' s).indicator (fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g₀ p.1 p.2)) (x, z)) =
          fun x ↦ ENNReal.ofReal (g₀ x z) := by
        ext x; simp [Set.indicator_of_mem (show (x, z) ∈ Prod.snd ⁻¹' s from hz)]
      rw [hind, Set.indicator_of_mem hz,
        ← ofReal_integral_eq_lintegral_ofReal (hg₀.integrable z) (ae_of_all μX (hg₀.nonneg · z)),
        hg₀.integral_eq_one z, ENNReal.ofReal_one]
    · have hind : (fun x : 𝒳 ↦
          (Prod.snd ⁻¹' s).indicator (fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g₀ p.1 p.2)) (x, z)) =
          fun _ ↦ 0 := by
        ext x; simp [Set.indicator_of_notMem (show (x, z) ∉ Prod.snd ⁻¹' s from hz)]
      rw [hind, Set.indicator_of_notMem hz, lintegral_zero]
  have hrew : (∫⁻ z, ∫⁻ x,
      (Prod.snd ⁻¹' s).indicator (fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g₀ p.1 p.2)) (x, z) ∂μX ∂PZ) =
      ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂PZ :=
    lintegral_congr fun z ↦ hfib z
  rw [hrew, lintegral_indicator hs, setLIntegral_one]

/-- The marginal distribution of `X` induced by `PZ` and `g₀`. -/
def marginalXMeasure (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ : 𝒳 → 𝒵 → ℝ) : Measure 𝒳 :=
  (jointXZMeasure μX PZ g₀).map Prod.fst

/-- Definitional formula for `marginalXMeasure`. -/
theorem marginalXMeasure_def (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ : 𝒳 → 𝒵 → ℝ) :
    marginalXMeasure μX PZ g₀ = (jointXZMeasure μX PZ g₀).map Prod.fst := by
  rfl

/-- `marginalXMeasure μX PZ g₀` is a probability measure. -/
theorem isProbabilityMeasure_marginalXMeasure (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) :
    IsProbabilityMeasure (marginalXMeasure μX PZ g₀) := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance

/-- Integrability of bounded measurable functions under `jointXZMeasure`. -/
theorem integrable_jointXZMeasure_of_bdd (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 × 𝒵 → ℝ} (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ p, |f p| ≤ C) :
    Integrable f (jointXZMeasure μX PZ g₀) := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hbdd p))

/-- Iterated integral formula for `jointXZMeasure`. -/
theorem integral_jointXZMeasure (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 × 𝒵 → ℝ}
    (hf : Integrable f (jointXZMeasure μX PZ g₀)) :
    ∫ p, f p ∂(jointXZMeasure μX PZ g₀) = ∫ z, ∫ x, g₀ x z * f (x, z) ∂μX ∂PZ := by
  have hmeas : Measurable (fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g₀ p.1 p.2)) :=
    hg₀.measurable.ennreal_ofReal
  rw [jointXZMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hprod : Integrable (fun p : 𝒳 × 𝒵 ↦ (ENNReal.ofReal (g₀ p.1 p.2)).toReal • f p)
      (μX.prod PZ) := by
    have hmul : Integrable (fun p : 𝒳 × 𝒵 ↦ f p * (ENNReal.ofReal (g₀ p.1 p.2)).toReal)
        (μX.prod PZ) :=
      (integrable_withDensity_iff hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hf
    refine hmul.congr (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  have heq : (fun p : 𝒳 × 𝒵 ↦ (ENNReal.ofReal (g₀ p.1 p.2)).toReal • f p) =
      fun p : 𝒳 × 𝒵 ↦ g₀ p.1 p.2 * f p := by
    ext p; rw [ENNReal.toReal_ofReal (hg₀.nonneg p.1 p.2), smul_eq_mul]
  rw [heq] at hprod ⊢
  exact integral_prod_symm (fun p : 𝒳 × 𝒵 ↦ g₀ p.1 p.2 * f p) hprod

/-- Iterated integral formula for `marginalXMeasure`. -/
theorem integral_marginalXMeasure (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 → ℝ} (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(marginalXMeasure μX PZ g₀) = ∫ z, ∫ x, g₀ x z * f x ∂μX ∂PZ := by
  rw [marginalXMeasure_def, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  exact integral_jointXZMeasure μX PZ hg₀
    (integrable_jointXZMeasure_of_bdd μX PZ hg₀ (hf.comp measurable_fst) (fun p ↦ hbdd p.1))

/-- Bounded measurable functions on `𝒳` belong to `L²(marginalXMeasure μX PZ g₀)`. -/
theorem memLp_two_marginalXMeasure_of_bdd (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 → ℝ} (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    MemLp f 2 (marginalXMeasure μX PZ g₀) := by
  have := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hbdd x))

/-- Embedded `L²(PX)` element for a bounded measurable function `f : 𝒳 → ℝ`. -/
def toLpX (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 → ℝ} (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) : Lp ℝ 2 (marginalXMeasure μX PZ g₀) :=
  (memLp_two_marginalXMeasure_of_bdd μX PZ hg₀ hf hbdd).toLp f

/-- A.e. coercion equality for `toLpX`. -/
theorem coeFn_toLpX (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 → ℝ} (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    (toLpX μX PZ hg₀ hf hbdd : 𝒳 → ℝ) =ᵐ[marginalXMeasure μX PZ g₀] f :=
  MemLp.coeFn_toLp _

/-- Squared norm of `toLpX` equals the `L²(PX)` integral. -/
theorem norm_sq_toLpX (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 → ℝ} (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    ‖toLpX μX PZ hg₀ hf hbdd‖ ^ 2 = ∫ x, (f x) ^ 2 ∂(marginalXMeasure μX PZ g₀) := by
  have hae : (toLpX μX PZ hg₀ hf hbdd : 𝒳 → ℝ) =ᵐ[marginalXMeasure μX PZ g₀] f :=
    MemLp.coeFn_toLp _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [RCLike.inner_apply, conj_trivial, ← sq]
  exact integral_congr_ae (hae.mono fun x hx ↦ by simp [hx])

/-- Squared `L²(PX)` norm written as an iterated integral against `g₀`. -/
theorem l2Norm_marginalXMeasure_sq (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 → ℝ} (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    (ProbabilityTheory.l2Norm (marginalXMeasure μX PZ g₀) f) ^ 2 =
      ∫ z, ∫ x, g₀ x z * (f x) ^ 2 ∂μX ∂PZ := by
  rw [ProbabilityTheory.l2Norm_sq]
  exact integral_marginalXMeasure μX PZ hg₀ (hf.pow_const 2) (C := C ^ 2)
    (fun x ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd x) 2)

end ConditionalDensities

/-! ### 2. Conditional Expectation Operators and Least-Norm NPIV Solution -/

section ConditionalExpectationOperators

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳]

/-- Pointwise conditional expectation `(T_g h)(z) = ∫ x, g x z * h x ∂μX` associated with a
conditional density `g : 𝒳 → 𝒵 → ℝ`. -/
def condExpFn (μX : Measure 𝒳) (g : 𝒳 → 𝒵 → ℝ) (h : 𝒳 → ℝ) (z : 𝒵) : ℝ :=
  ∫ x, g x z * h x ∂μX

/-- Definitional formula for `condExpFn`. -/
theorem condExpFn_def (μX : Measure 𝒳) (g : 𝒳 → 𝒵 → ℝ) (h : 𝒳 → ℝ) (z : 𝒵) :
    condExpFn μX g h z = ∫ x, g x z * h x ∂μX := by
  rfl

/-- Evaluation rule for `condExpFn`. -/
@[grind =]
theorem condExpFn_apply (μX : Measure 𝒳) (g : 𝒳 → 𝒵 → ℝ) (h : 𝒳 → ℝ) (z : 𝒵) :
    condExpFn μX g h z = ∫ x, g x z * h x ∂μX := by
  rfl

/-- `condExpFn` vanishes at `0`. -/
@[simp]
theorem condExpFn_zero (μX : Measure 𝒳) (g : 𝒳 → 𝒵 → ℝ) :
    condExpFn μX g 0 = 0 := by
  ext z; simp [condExpFn_def]

variable [MeasurableSpace 𝒵]

/-- `condExpFn` commutes with subtraction of bounded measurable functions. -/
theorem condExpFn_sub (μX : Measure 𝒳) {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g)
    {h₁ h₂ : 𝒳 → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {C₁ C₂ : ℝ} (hb₁ : ∀ x, |h₁ x| ≤ C₁) (hb₂ : ∀ x, |h₂ x| ≤ C₂) (z : 𝒵) :
    condExpFn μX g (fun x ↦ h₁ x - h₂ x) z = condExpFn μX g h₁ z - condExpFn μX g h₂ z := by
  have hint₁ : Integrable (fun x ↦ g x z * h₁ x) μX := by
    refine ((hg.integrable z).const_mul C₁).mono'
      (((hg.measurable.comp measurable_prodMk_right).mul hh₁).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg x z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb₁ x) (hg.nonneg x z)
  have hint₂ : Integrable (fun x ↦ g x z * h₂ x) μX := by
    refine ((hg.integrable z).const_mul C₂).mono'
      (((hg.measurable.comp measurable_prodMk_right).mul hh₂).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg x z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb₂ x) (hg.nonneg x z)
  simp only [condExpFn_apply]
  rw [← integral_sub hint₁ hint₂]
  exact integral_congr_ae (ae_of_all μX fun x ↦ by ring)

/-- `condExpFn` commutes with finite linear combinations of bounded measurable functions. -/
theorem condExpFn_sum_smul (μX : Measure 𝒳) {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g)
    {M : ℕ} (θ : Fin M → ℝ) (h : Fin M → 𝒳 → ℝ) (hh : ∀ j, Measurable (h j))
    {C : ℝ} (hb : ∀ j x, |h j x| ≤ C) (z : 𝒵) :
    condExpFn μX g (fun x ↦ ∑ j : Fin M, θ j * h j x) z =
      ∑ j : Fin M, θ j * condExpFn μX g (h j) z := by
  have hint : ∀ j : Fin M, Integrable (fun x ↦ θ j * (g x z * h j x)) μX := fun j ↦ by
    refine ((hg.integrable z).const_mul (|θ j| * C)).mono'
      (((hg.measurable.comp measurable_prodMk_right).mul (hh j)).const_mul _
        |>.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg.nonneg x z)]
    calc |θ j| * (g x z * |h j x|)
        ≤ |θ j| * (g x z * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb j x) (hg.nonneg x z))
            (abs_nonneg _)
      _ = |θ j| * C * g x z := by ring
  simp only [condExpFn_apply]
  have hrew : (fun x ↦ g x z * ∑ j : Fin M, θ j * h j x) =
      fun x ↦ ∑ j : Fin M, θ j * (g x z * h j x) := by
    ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun j _ ↦ hint j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- Joint measurability of `g` and measurability of `h` imply measurability of
`condExpFn μX g h`. -/
theorem measurable_condExpFn (μX : Measure 𝒳) [SigmaFinite μX] {g : 𝒳 → 𝒵 → ℝ}
    (hg : IsCondDensity μX g) {h : 𝒳 → ℝ} (hh : Measurable h) :
    Measurable (condExpFn μX g h) := by
  have hsm : StronglyMeasurable (Function.uncurry fun x z ↦ g x z * h x) :=
    (hg.measurable.mul (hh.comp measurable_fst)).stronglyMeasurable
  exact hsm.integral_prod_left.measurable

/-- Pointwise uniform envelope preservation for `condExpFn`. -/
theorem abs_condExpFn_le (μX : Measure 𝒳) {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g)
    {h : 𝒳 → ℝ} {C : ℝ} (hh : Measurable h) (hbdd : ∀ x, |h x| ≤ C) (z : 𝒵) :
    |condExpFn μX g h z| ≤ C := by
  have hint : Integrable (fun x ↦ g x z * h x) μX := by
    refine ((hg.integrable z).const_mul C).mono'
      (((hg.measurable.comp measurable_prodMk_right).mul hh).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg x z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbdd x) (hg.nonneg x z)
  rw [condExpFn_apply]
  calc |∫ x, g x z * h x ∂μX|
      ≤ ∫ x, |g x z * h x| ∂μX := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * g x z ∂μX := integral_mono hint.abs ((hg.integrable z).const_mul C) fun x ↦ by
        rw [abs_mul, abs_of_nonneg (hg.nonneg x z), mul_comm]
        exact mul_le_mul_of_nonneg_right (hbdd x) (hg.nonneg x z)
    _ = C * ∫ x, g x z ∂μX := integral_const_mul _ _
    _ = C := by rw [hg.integral_eq_one z, mul_one]

/-- Bounded measurable functions map under `condExpFn` into `L²(PZ)` for any conditional density. -/
theorem memLp_two_condExpFn_of_bdd (μX : Measure 𝒳) (PZ : Measure 𝒵) [SigmaFinite μX]
    [IsProbabilityMeasure PZ] {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g)
    {h : 𝒳 → ℝ} {C : ℝ} (hh : Measurable h) (hbdd : ∀ x, |h x| ≤ C) :
    MemLp (condExpFn μX g h) 2 PZ :=
  MemLp.of_bound (measurable_condExpFn μX hg hh).aestronglyMeasurable C
    (ae_of_all PZ fun z ↦ (Real.norm_eq_abs _).trans_le (abs_condExpFn_le μX hg hh hbdd z))

/-- `L²(PX)` contraction estimate and fiberwise integrability for `condExpFn μX g₀` on general
`L²(PX)` measurable functions. -/
theorem memLp_two_and_integral_sq_condExpFn_le (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 → ℝ}
    (hf : MemLp f 2 (marginalXMeasure μX PZ g₀)) (hf_meas : Measurable f) :
    (∀ᵐ z ∂PZ, Integrable (fun x ↦ g₀ x z * f x) μX) ∧
      MemLp (condExpFn μX g₀ f) 2 PZ ∧
      ∫ z, (condExpFn μX g₀ f z) ^ 2 ∂PZ ≤
        ∫ x, (f x) ^ 2 ∂(marginalXMeasure μX PZ g₀) := by
  have hPX_prob := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hf_sq_int : Integrable (fun x ↦ (f x) ^ 2) (marginalXMeasure μX PZ g₀) := by
    simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  have hprod_int : Integrable (fun p : 𝒳 × 𝒵 ↦ (f p.1) ^ 2) (jointXZMeasure μX PZ g₀) :=
    (integrable_map_measure ((hf_meas.pow_const 2).aestronglyMeasurable)
      measurable_fst.aemeasurable).mp hf_sq_int
  have hprod_base : Integrable (fun p : 𝒳 × 𝒵 ↦ g₀ p.1 p.2 * (f p.1) ^ 2) (μX.prod PZ) := by
    have hmeas_g : Measurable (fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g₀ p.1 p.2)) :=
      hg₀.measurable.ennreal_ofReal
    have h1 : Integrable (fun p : 𝒳 × 𝒵 ↦ (f p.1) ^ 2 * (ENNReal.ofReal (g₀ p.1 p.2)).toReal)
        (μX.prod PZ) :=
      (integrable_withDensity_iff hmeas_g (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hprod_int
    refine h1.congr (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hg₀.nonneg p.1 p.2), mul_comm]
  have hfib_int : ∀ᵐ z ∂PZ, Integrable (fun x ↦ g₀ x z * (f x) ^ 2) μX :=
    hprod_base.prod_left_ae
  have hz_int : Integrable (fun z ↦ ∫ x, g₀ x z * (f x) ^ 2 ∂μX) PZ := by
    simpa using hprod_base.integral_prod_right
  have hz_eq : ∫ z, ∫ x, g₀ x z * (f x) ^ 2 ∂μX ∂PZ =
      ∫ x, (f x) ^ 2 ∂(marginalXMeasure μX PZ g₀) := by
    rw [← integral_jointXZMeasure μX PZ hg₀ hprod_int, marginalXMeasure_def,
      integral_map measurable_fst.aemeasurable ((hf_meas.pow_const 2).aestronglyMeasurable)]
  have hae_both : ∀ᵐ z ∂PZ,
      Integrable (fun x ↦ g₀ x z * f x) μX ∧
        (condExpFn μX g₀ f z) ^ 2 ≤ ∫ x, g₀ x z * (f x) ^ 2 ∂μX := by
    filter_upwards [hfib_int] with z hfz
    let u : 𝒳 → ℝ := fun x ↦ Real.sqrt (g₀ x z)
    let v : 𝒳 → ℝ := fun x ↦ Real.sqrt (g₀ x z) * |f x|
    have hu_meas : Measurable u := (hg₀.measurable.comp measurable_prodMk_right).sqrt
    have hv_meas : Measurable v := hu_meas.mul (continuous_abs.measurable.comp hf_meas)
    have hu_mem : MemLp u 2 μX :=
      (memLp_two_iff_integrable_sq hu_meas.aestronglyMeasurable).mpr
        (by simpa only [u, Real.sq_sqrt (hg₀.nonneg _ z)] using hg₀.integrable z)
    have hv_mem : MemLp v 2 μX :=
      (memLp_two_iff_integrable_sq hv_meas.aestronglyMeasurable).mpr
        (by
          have heq : (fun x ↦ (v x) ^ 2) = fun x ↦ g₀ x z * (f x) ^ 2 := by
            ext x; dsimp only [v]; rw [mul_pow, Real.sq_sqrt (hg₀.nonneg x z), sq_abs]
          rw [heq]; exact hfz)
    have huv_int : Integrable (fun x ↦ u x * v x) μX := hu_mem.integrable_mul hv_mem
    have hprod_eq : (fun x ↦ u x * v x) = fun x ↦ |g₀ x z * f x| := by
      ext x; dsimp only [u, v]
      rw [← mul_assoc, Real.mul_self_sqrt (hg₀.nonneg x z), abs_mul,
        abs_of_nonneg (hg₀.nonneg x z)]
    have hgf_int : Integrable (fun x ↦ g₀ x z * f x) μX := by
      refine huv_int.mono'
        (((hg₀.measurable.comp measurable_prodMk_right).mul hf_meas).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, ← congrFun hprod_eq x]
    have habs_le : |condExpFn μX g₀ f z| ≤ ∫ x, u x * v x ∂μX := by
      rw [condExpFn_apply]
      calc |∫ x, g₀ x z * f x ∂μX|
          ≤ ∫ x, |g₀ x z * f x| ∂μX := abs_integral_le_integral_abs
        _ = ∫ x, u x * v x ∂μX :=
            integral_congr_ae (ae_of_all μX fun x ↦ (congrFun hprod_eq x).symm)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu_mem hv_mem
    have hu_sq : ∫ x, (u x) ^ 2 ∂μX = 1 := by
      simp_rw [u, Real.sq_sqrt (hg₀.nonneg _ z)]; exact hg₀.integral_eq_one z
    have hv_sq : ∫ x, (v x) ^ 2 ∂μX = ∫ x, g₀ x z * (f x) ^ 2 ∂μX := by
      refine integral_congr_ae (ae_of_all μX fun x ↦ ?_)
      dsimp only [v]; rw [mul_pow, Real.sq_sqrt (hg₀.nonneg x z), sq_abs]
    rw [hu_sq, one_mul, hv_sq] at hcs
    refine ⟨hgf_int, ?_⟩
    calc (condExpFn μX g₀ f z) ^ 2
        = |condExpFn μX g₀ f z| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ x, u x * v x ∂μX) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ ≤ ∫ x, g₀ x z * (f x) ^ 2 ∂μX := hcs
  have hT_meas : Measurable (condExpFn μX g₀ f) := measurable_condExpFn μX hg₀ hf_meas
  have hT_sq_int : Integrable (fun z ↦ (condExpFn μX g₀ f z) ^ 2) PZ := by
    refine hz_int.mono' (hT_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hae_both] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz.2
  exact ⟨hae_both.mono fun _ h ↦ h.1,
    (memLp_two_iff_integrable_sq hT_meas.aestronglyMeasurable).mpr hT_sq_int,
    (integral_mono_ae hT_sq_int hz_int (hae_both.mono fun _ h ↦ h.2)).trans_eq hz_eq⟩

private lemma condExpFn_ae_eq_of_ae_eq (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f₁ f₂ : 𝒳 → ℝ}
    (hf₁ : MemLp f₁ 2 (marginalXMeasure μX PZ g₀)) (hf₁_meas : Measurable f₁)
    (hf₂ : MemLp f₂ 2 (marginalXMeasure μX PZ g₀)) (hf₂_meas : Measurable f₂)
    (hae : f₁ =ᵐ[marginalXMeasure μX PZ g₀] f₂) :
    condExpFn μX g₀ f₁ =ᵐ[PZ] condExpFn μX g₀ f₂ := by
  have h1 := memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ hf₁ hf₁_meas
  have h2 := memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ hf₂ hf₂_meas
  have hsub := memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ (hf₁.sub hf₂)
    (hf₁_meas.sub hf₂_meas)
  have hzero : ∫ x, (f₁ x - f₂ x) ^ 2 ∂(marginalXMeasure μX PZ g₀) = 0 := by
    have hae0 : (fun x ↦ (f₁ x - f₂ x) ^ 2) =ᵐ[marginalXMeasure μX PZ g₀] 0 := by
      filter_upwards [hae] with x hx; simp [hx]
    rw [integral_congr_ae hae0]
    exact integral_zero _ _
  have hT_sq_int : Integrable (fun z ↦ (condExpFn μX g₀ (fun x ↦ f₁ x - f₂ x) z) ^ 2) PZ :=
    (memLp_two_iff_integrable_sq
      (measurable_condExpFn μX hg₀ (hf₁_meas.sub hf₂_meas)).aestronglyMeasurable).mp hsub.2.1
  have hT_int_zero : ∫ z, (condExpFn μX g₀ (fun x ↦ f₁ x - f₂ x) z) ^ 2 ∂PZ = 0 :=
    le_antisymm (hsub.2.2.trans_eq hzero) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_sq_zero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all PZ fun _ ↦ sq_nonneg _) hT_sq_int).mp hT_int_zero
  filter_upwards [h1.1, h2.1, hae_sq_zero] with z hz₁ hz₂ hz_sq
  have hz_diff : condExpFn μX g₀ (fun x ↦ f₁ x - f₂ x) z = 0 :=
    sq_eq_zero_iff.mp hz_sq
  simp only [condExpFn_apply] at hz_diff ⊢
  have hlin : ∫ x, g₀ x z * (f₁ x - f₂ x) ∂μX =
      (∫ x, g₀ x z * f₁ x ∂μX) - ∫ x, g₀ x z * f₂ x ∂μX := by
    rw [← integral_sub hz₁ hz₂]
    exact integral_congr_ae (ae_of_all μX fun x ↦ by ring)
  linarith

private lemma norm_sq_lp_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  have hae : (hf.toLp f : α → ℝ) =ᵐ[μ] f := MemLp.coeFn_toLp hf
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [RCLike.inner_apply, conj_trivial, ← sq]
  exact integral_congr_ae (hae.mono fun x hx ↦ by simp [hx])

/-- The conditional expectation operator `T : L²(PX) →L[ℝ] L²(PZ)` sending `h(X)` to
`E[h(X) | Z]` under the true conditional density `g₀`. -/
def condExpOp (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] (g₀ : 𝒳 → 𝒵 → ℝ)
    (hg₀ : IsCondDensity μX g₀) :
    Lp ℝ 2 (marginalXMeasure μX PZ g₀) →L[ℝ] Lp ℝ 2 PZ :=
  let PX := marginalXMeasure μX PZ g₀
  let rep : Lp ℝ 2 PX → 𝒳 → ℝ := fun h ↦ (Lp.aestronglyMeasurable h).mk h
  let hrep_meas : ∀ h : Lp ℝ 2 PX, Measurable (rep h) :=
    fun h ↦ (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
  let hrep_mem : ∀ h : Lp ℝ 2 PX, MemLp (rep h) 2 PX :=
    fun h ↦ (Lp.memLp h).ae_eq (Lp.aestronglyMeasurable h).ae_eq_mk
  LinearMap.mkContinuous
    { toFun := fun h ↦
        (memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ (hrep_mem h) (hrep_meas h)).2.1.toLp
          (condExpFn μX g₀ (rep h))
      map_add' := fun h₁ h₂ ↦ by
        have h1 := memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ (hrep_mem h₁) (hrep_meas h₁)
        have h2 := memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ (hrep_mem h₂) (hrep_meas h₂)
        have hae_sum : rep (h₁ + h₂) =ᵐ[PX] fun x ↦ rep h₁ x + rep h₂ x := by
          filter_upwards [(Lp.aestronglyMeasurable (h₁ + h₂)).ae_eq_mk,
            Lp.coeFn_add h₁ h₂, (Lp.aestronglyMeasurable h₁).ae_eq_mk,
            (Lp.aestronglyMeasurable h₂).ae_eq_mk] with x hx12 hxadd hx1 hx2
          have hx12' : ((h₁ + h₂ : Lp ℝ 2 PX) : 𝒳 → ℝ) x = rep (h₁ + h₂) x := hx12
          have hx1' : (h₁ : 𝒳 → ℝ) x = rep h₁ x := hx1
          have hx2' : (h₂ : 𝒳 → ℝ) x = rep h₂ x := hx2
          rw [← hx12', hxadd, Pi.add_apply, hx1', hx2']
        have hae_T : condExpFn μX g₀ (rep (h₁ + h₂)) =ᵐ[PZ]
            fun z ↦ condExpFn μX g₀ (rep h₁) z + condExpFn μX g₀ (rep h₂) z := by
          refine (condExpFn_ae_eq_of_ae_eq μX PZ hg₀ (hrep_mem (h₁ + h₂)) (hrep_meas (h₁ + h₂))
            ((hrep_mem h₁).add (hrep_mem h₂)) ((hrep_meas h₁).add (hrep_meas h₂)) hae_sum).trans ?_
          filter_upwards [h1.1, h2.1] with z hz₁ hz₂
          simp only [condExpFn_apply]
          rw [← integral_add hz₁ hz₂]
          exact integral_congr_ae (ae_of_all μX fun x ↦ by dsimp only; rw [Pi.add_apply]; ring)
        rw [← MemLp.toLp_add h1.2.1 h2.2.1]
        exact MemLp.toLp_congr _ _ hae_T
      map_smul' := fun c h ↦ by
        have h1 := memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ (hrep_mem h) (hrep_meas h)
        have hae_smul : rep (c • h) =ᵐ[PX] fun x ↦ c * rep h x := by
          filter_upwards [(Lp.aestronglyMeasurable (c • h)).ae_eq_mk,
            Lp.coeFn_smul c h, (Lp.aestronglyMeasurable h).ae_eq_mk] with x hxch hxsmul hxh
          have hxch' : ((c • h : Lp ℝ 2 PX) : 𝒳 → ℝ) x = rep (c • h) x := hxch
          have hxh' : (h : 𝒳 → ℝ) x = rep h x := hxh
          rw [← hxch', hxsmul, Pi.smul_apply, smul_eq_mul, hxh']
        have hae_T : condExpFn μX g₀ (rep (c • h)) =ᵐ[PZ]
            fun z ↦ c * condExpFn μX g₀ (rep h) z := by
          refine (condExpFn_ae_eq_of_ae_eq μX PZ hg₀ (hrep_mem (c • h)) (hrep_meas (c • h))
            ((hrep_mem h).const_mul c) ((hrep_meas h).const_mul c) hae_smul).trans ?_
          filter_upwards [h1.1] with z hz
          simp only [condExpFn_apply, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all μX fun x ↦ by dsimp only; ring)
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c h1.2.1]
        exact MemLp.toLp_congr _ _ hae_T }
    1
    (fun h ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have h1 := memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ (hrep_mem h) (hrep_meas h)
      have hnorm_lhs : ‖h1.2.1.toLp (condExpFn μX g₀ (rep h))‖ ^ 2 =
          ∫ z, (condExpFn μX g₀ (rep h) z) ^ 2 ∂PZ :=
        norm_sq_lp_eq_integral PZ _ h1.2.1
      have hnorm_rhs : ‖h‖ ^ 2 = ∫ x, (rep h x) ^ 2 ∂PX := by
        have heq : h = (hrep_mem h).toLp (rep h) := by
          refine Lp.ext ?_
          exact (Lp.aestronglyMeasurable h).ae_eq_mk.trans (MemLp.coeFn_toLp (hrep_mem h)).symm
        conv_lhs => rw [heq]
        exact norm_sq_lp_eq_integral PX _ (hrep_mem h)
      change ‖h1.2.1.toLp (condExpFn μX g₀ (rep h))‖ ^ 2 ≤ ‖h‖ ^ 2
      rw [hnorm_lhs, hnorm_rhs]
      exact h1.2.2)

/-- `condExpOp` is a contraction: `‖condExpOp μX PZ g₀ hg₀‖ ≤ 1`. -/
theorem norm_condExpOp_le_one (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] (g₀ : 𝒳 → 𝒵 → ℝ)
    (hg₀ : IsCondDensity μX g₀) :
    ‖condExpOp μX PZ g₀ hg₀‖ ≤ 1 := by
  dsimp only [condExpOp]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Action of `condExpOp` on `MemLp.toLp f hf` for measurable `f`. -/
theorem condExpOp_toLp (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 → ℝ}
    (hf : MemLp f 2 (marginalXMeasure μX PZ g₀)) (hf_meas : Measurable f) :
    condExpOp μX PZ g₀ hg₀ (hf.toLp f) =
      (memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ hf hf_meas).2.1.toLp
        (condExpFn μX g₀ f) := by
  let PX := marginalXMeasure μX PZ g₀
  let rep_f := (Lp.aestronglyMeasurable (hf.toLp f)).mk (hf.toLp f)
  have hrep_meas : Measurable rep_f :=
    (Lp.aestronglyMeasurable (hf.toLp f)).stronglyMeasurable_mk.measurable
  have hrep_mem : MemLp rep_f 2 PX :=
    (Lp.memLp (hf.toLp f)).ae_eq (Lp.aestronglyMeasurable (hf.toLp f)).ae_eq_mk
  have hae : rep_f =ᵐ[PX] f :=
    (Lp.aestronglyMeasurable (hf.toLp f)).ae_eq_mk.symm.trans (MemLp.coeFn_toLp hf)
  exact MemLp.toLp_congr
    (memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ hrep_mem hrep_meas).2.1
    (memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ hf hf_meas).2.1
    (condExpFn_ae_eq_of_ae_eq μX PZ hg₀ hrep_mem hrep_meas hf hf_meas hae)

/-- Squared `L²(PZ)` norm of `condExpOp` applied to `toLpX`. -/
theorem norm_sq_condExpOp_toLpX (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 → ℝ} (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    ‖condExpOp μX PZ g₀ hg₀ (toLpX μX PZ hg₀ hf hbdd)‖ ^ 2 =
      ∫ z, (condExpFn μX g₀ f z) ^ 2 ∂PZ := by
  dsimp only [toLpX]
  rw [condExpOp_toLp μX PZ hg₀ _ hf]
  exact norm_sq_lp_eq_integral PZ _ _

private lemma memLp_comp_projZ (PZ : Measure 𝒵)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    (hPZ_map : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ) (f : Lp ℝ 2 PZ) :
    MemLp (fun ω : 𝒳 × ℝ × 𝒵 ↦ (f : 𝒵 → ℝ) ω.2.2) 2 PXYZ ∧
      ∫ ω, ((f : 𝒵 → ℝ) ω.2.2) ^ 2 ∂PXYZ = ‖f‖ ^ 2 := by
  let πZ : 𝒳 × ℝ × 𝒵 → 𝒵 := fun ω ↦ ω.2.2
  have hπZ : Measurable πZ := measurable_snd.comp measurable_snd
  let f_mk : 𝒵 → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hf_mk_meas : Measurable f_mk :=
    (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf_mk_mem : MemLp f_mk 2 PZ :=
    (Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk
  have hcomp_mem : MemLp (fun ω ↦ f_mk (πZ ω)) 2 PXYZ :=
    hf_mk_mem.comp_measurePreserving ⟨hπZ, hPZ_map⟩
  have hae : (fun ω ↦ f_mk (πZ ω)) =ᵐ[PXYZ] fun ω ↦ (f : 𝒵 → ℝ) (πZ ω) := by
    let N : Set 𝒵 := toMeasurable PZ {z | f z ≠ f_mk z}
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable PZ _
    have hN_null : PZ N = 0 :=
      (measure_toMeasurable _).trans (ae_iff.mp (Lp.aestronglyMeasurable f).ae_eq_mk)
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_)
      (by
        rw [← Measure.map_apply hπZ hN_meas]
        change (PXYZ.map (fun ω ↦ ω.2.2)) N = 0
        rw [hPZ_map]; exact hN_null)
    exact subset_toMeasurable PZ _ (Ne.symm hω)
  refine ⟨hcomp_mem.ae_eq hae, ?_⟩
  have hint_eq : ∫ ω, ((f : 𝒵 → ℝ) (πZ ω)) ^ 2 ∂PXYZ = ∫ ω, (f_mk (πZ ω)) ^ 2 ∂PXYZ :=
    integral_congr_ae (hae.mono fun _ h ↦ by simp [h])
  have hmap_eq : ∫ ω, (f_mk (πZ ω)) ^ 2 ∂PXYZ = ∫ z, (f_mk z) ^ 2 ∂PZ := by
    rw [← hPZ_map, integral_map hπZ.aemeasurable (hf_mk_meas.pow_const 2).aestronglyMeasurable]
  have hnorm_eq : ‖f‖ ^ 2 = ∫ z, (f_mk z) ^ 2 ∂PZ := by
    have heq : f = hf_mk_mem.toLp f_mk := by
      refine Lp.ext ?_
      exact (Lp.aestronglyMeasurable f).ae_eq_mk.trans (MemLp.coeFn_toLp hf_mk_mem).symm
    conv_lhs => rw [heq]
    exact norm_sq_lp_eq_integral PZ _ hf_mk_mem
  rw [hint_eq, hmap_eq, hnorm_eq]

/-- The conditional expectation `r₀ = E[Y | Z] ∈ L²(PZ)` characterized via Riesz representation. -/
def condExpY (PZ : Measure 𝒵)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y) : Lp ℝ 2 PZ :=
  have hY_mem : MemLp (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.1) 2 PXYZ :=
    MemLp.of_bound (measurable_fst.comp measurable_snd).aestronglyMeasurable C_Y
      (hY_bdd.mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h)
  have hY_sq : ∫ ω, (ω.2.1) ^ 2 ∂PXYZ ≤ C_Y ^ 2 := by
    have h1 : Integrable (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.2.1) ^ 2) PXYZ := by
      simpa [Real.norm_eq_abs, sq_abs] using hY_mem.integrable_sq
    calc ∫ ω, (ω.2.1) ^ 2 ∂PXYZ
        ≤ ∫ _ : 𝒳 × ℝ × 𝒵, C_Y ^ 2 ∂PXYZ :=
          integral_mono_ae h1 (integrable_const _) (hY_bdd.mono fun ω h ↦ by
            change ω.2.1 ^ 2 ≤ C_Y ^ 2
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h 2)
      _ = C_Y ^ 2 := by simp
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 PZ)).symm
    (LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ ω, ω.2.1 * (f : 𝒵 → ℝ) ω.2.2 ∂PXYZ
        map_add' := fun f g ↦ by
          have hf := (memLp_comp_projZ PZ PXYZ hPZ_map f).1
          have hg := (memLp_comp_projZ PZ PXYZ hPZ_map g).1
          have hae : (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.1 * ((f + g : Lp ℝ 2 PZ) : 𝒵 → ℝ) ω.2.2) =ᵐ[PXYZ]
              fun ω ↦ ω.2.1 * (f : 𝒵 → ℝ) ω.2.2 + ω.2.1 * (g : 𝒵 → ℝ) ω.2.2 := by
            let N : Set 𝒵 := toMeasurable PZ {z | (f + g : Lp ℝ 2 PZ) z ≠ f z + g z}
            have hN_null : PZ N = 0 :=
              (measure_toMeasurable _).trans (ae_iff.mp (Lp.coeFn_add f g))
            rw [Filter.EventuallyEq, ae_iff]
            refine measure_mono_null (fun ω hω ↦ ?_)
              (by
                rw [← Measure.map_apply (measurable_snd.comp measurable_snd)
                  (measurableSet_toMeasurable PZ _)]
                change (PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2)) N = 0
                rw [hPZ_map]; exact hN_null)
            exact subset_toMeasurable PZ _ fun heq ↦ hω (by
              have heq' : ((f + g : Lp ℝ 2 PZ) : 𝒵 → ℝ) ω.2.2 = f ω.2.2 + g ω.2.2 := heq
              change ω.2.1 * (f + g) ω.2.2 = ω.2.1 * f ω.2.2 + ω.2.1 * g ω.2.2
              rw [heq']; ring)
          rw [integral_congr_ae hae]
          exact integral_add (hY_mem.integrable_mul hf) (hY_mem.integrable_mul hg)
        map_smul' := fun c f ↦ by
          have hf := (memLp_comp_projZ PZ PXYZ hPZ_map f).1
          have hae : (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.1 * ((c • f : Lp ℝ 2 PZ) : 𝒵 → ℝ) ω.2.2) =ᵐ[PXYZ]
              fun ω ↦ c * (ω.2.1 * (f : 𝒵 → ℝ) ω.2.2) := by
            let N : Set 𝒵 := toMeasurable PZ {z | (c • f : Lp ℝ 2 PZ) z ≠ c * f z}
            have hN_null : PZ N = 0 :=
              (measure_toMeasurable _).trans (ae_iff.mp (Lp.coeFn_smul c f))
            rw [Filter.EventuallyEq, ae_iff]
            refine measure_mono_null (fun ω hω ↦ ?_)
              (by
                rw [← Measure.map_apply (measurable_snd.comp measurable_snd)
                  (measurableSet_toMeasurable PZ _)]
                change (PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2)) N = 0
                rw [hPZ_map]; exact hN_null)
            exact subset_toMeasurable PZ _ fun heq ↦ hω (by
              have heq' : ((c • f : Lp ℝ 2 PZ) : 𝒵 → ℝ) ω.2.2 = c * f ω.2.2 := heq
              change ω.2.1 * (c • f) ω.2.2 = c * (ω.2.1 * f ω.2.2)
              rw [heq']; ring)
          rw [RingHom.id_apply, integral_congr_ae hae, integral_const_mul, smul_eq_mul] }
      C_Y
      (fun f ↦ by
        have hf := memLp_comp_projZ PZ PXYZ hPZ_map f
        have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hY_mem hf.1
        rw [hf.2] at hcs
        have hsq : |∫ ω, ω.2.1 * (f : 𝒵 → ℝ) ω.2.2 ∂PXYZ| ^ 2 ≤ (C_Y * ‖f‖) ^ 2 := by
          calc |∫ ω, ω.2.1 * (f : 𝒵 → ℝ) ω.2.2 ∂PXYZ| ^ 2
              = (∫ ω, ω.2.1 * (f : 𝒵 → ℝ) ω.2.2 ∂PXYZ) ^ 2 := sq_abs _
            _ ≤ (∫ ω, (ω.2.1) ^ 2 ∂PXYZ) * ‖f‖ ^ 2 := hcs
            _ ≤ C_Y ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hY_sq (sq_nonneg _)
            _ = (C_Y * ‖f‖) ^ 2 := by ring
        change |∫ ω, ω.2.1 * (f : 𝒵 → ℝ) ω.2.2 ∂PXYZ| ≤ C_Y * ‖f‖
        nlinarith [abs_nonneg (∫ ω, ω.2.1 * (f : 𝒵 → ℝ) ω.2.2 ∂PXYZ),
          mul_nonneg hCY (norm_nonneg f)]))

/-- Inner product defining property of `condExpY`: `⟪condExpY, f⟫ = E[Y * f(Z)]`. -/
theorem inner_condExpY (PZ : Measure 𝒵)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y) (f : Lp ℝ 2 PZ) :
    ⟪condExpY PZ PXYZ hPZ_map hCY hY_bdd, f⟫_ℝ = ∫ ω, ω.2.1 * (f : 𝒵 → ℝ) ω.2.2 ∂PXYZ := by
  rw [condExpY, InnerProductSpace.toDual_symm_apply]; rfl

/-- Orthogonal projection identity for `E[(Y - u(Z))²]` around `r₀ = condExpY`. -/
theorem integral_sq_sub_condExp_eq (PZ : Measure 𝒵)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y) (u : Lp ℝ 2 PZ) :
    ∫ ω, (ω.2.1 - (u : 𝒵 → ℝ) ω.2.2) ^ 2 ∂PXYZ =
      ((∫ ω, (ω.2.1) ^ 2 ∂PXYZ) - ‖condExpY PZ PXYZ hPZ_map hCY hY_bdd‖ ^ 2) +
        ‖condExpY PZ PXYZ hPZ_map hCY hY_bdd - u‖ ^ 2 := by
  have hY_mem : MemLp (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.1) 2 PXYZ :=
    MemLp.of_bound (measurable_fst.comp measurable_snd).aestronglyMeasurable C_Y
      (hY_bdd.mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h)
  have hu := memLp_comp_projZ PZ PXYZ hPZ_map u
  have hY2 : Integrable (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.2.1) ^ 2) PXYZ := by
    simpa [Real.norm_eq_abs, sq_abs] using hY_mem.integrable_sq
  have hu2 : Integrable (fun ω : 𝒳 × ℝ × 𝒵 ↦ ((u : 𝒵 → ℝ) ω.2.2) ^ 2) PXYZ := by
    simpa [Real.norm_eq_abs, sq_abs] using hu.1.integrable_sq
  have hYu : Integrable (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.1 * (u : 𝒵 → ℝ) ω.2.2) PXYZ :=
    hY_mem.integrable_mul hu.1
  have hexp : (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.2.1 - (u : 𝒵 → ℝ) ω.2.2) ^ 2) =
      fun ω ↦ ((ω.2.1) ^ 2 - 2 * (ω.2.1 * (u : 𝒵 → ℝ) ω.2.2)) + ((u : 𝒵 → ℝ) ω.2.2) ^ 2 := by
    ext ω; ring
  have hsub_int : Integrable (fun ω : 𝒳 × ℝ × 𝒵 ↦
      (ω.2.1) ^ 2 - 2 * (ω.2.1 * (u : 𝒵 → ℝ) ω.2.2)) PXYZ :=
    hY2.sub (hYu.const_mul 2)
  rw [hexp, integral_add hsub_int hu2, integral_sub hY2 (hYu.const_mul 2),
    integral_const_mul, hu.2, ← inner_condExpY PZ PXYZ hPZ_map hCY hY_bdd u, norm_sub_sq_real]
  ring

/-- Existence of NPIV solutions (Assumption 1): `r₀ ∈ Range(T)`. -/
@[expose] def HasNPIVSolution (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] (g₀ : 𝒳 → 𝒵 → ℝ)
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y) : Prop :=
  ∃ h : Lp ℝ 2 (marginalXMeasure μX PZ g₀),
    condExpOp μX PZ g₀ hg₀ h = condExpY PZ PXYZ hPZ_map hCY hY_bdd

/-- Definitional expansion of `HasNPIVSolution`. -/
theorem hasNPIVSolution_def (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] (g₀ : 𝒳 → 𝒵 → ℝ)
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y) :
    HasNPIVSolution μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd =
      (∃ h : Lp ℝ 2 (marginalXMeasure μX PZ g₀),
        condExpOp μX PZ g₀ hg₀ h = condExpY PZ PXYZ hPZ_map hCY hY_bdd) :=
  rfl

/-- Characterization of `HasNPIVSolution`. -/
@[grind =]
theorem hasNPIVSolution_iff (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] (g₀ : 𝒳 → 𝒵 → ℝ)
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y) :
    HasNPIVSolution μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd ↔
      ∃ h : Lp ℝ 2 (marginalXMeasure μX PZ g₀),
        condExpOp μX PZ g₀ hg₀ h = condExpY PZ PXYZ hPZ_map hCY hY_bdd :=
  Iff.rfl

/-- The minimum-norm NPIV solution `h₀ = argmin_{T h = r₀} ‖h‖₂` (Equation 2). -/
def leastNormNPIV (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] (g₀ : 𝒳 → 𝒵 → ℝ)
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd) :
    Lp ℝ 2 (marginalXMeasure μX PZ g₀) :=
  ContinuousLinearMap.leastNormSolution (condExpOp μX PZ g₀ hg₀)
    (condExpY PZ PXYZ hPZ_map hCY hY_bdd) hex

/-- `leastNormNPIV` solves the conditional moment equation `T h₀ = r₀`. -/
@[simp]
theorem apply_leastNormNPIV (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] (g₀ : 𝒳 → 𝒵 → ℝ)
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd) :
    condExpOp μX PZ g₀ hg₀ (leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex) =
      condExpY PZ PXYZ hPZ_map hCY hY_bdd :=
  ContinuousLinearMap.apply_leastNormSolution _ _ hex

/-- `leastNormNPIV` has minimal `L²(PX)` norm among all NPIV solutions. -/
theorem norm_leastNormNPIV_le (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] (g₀ : 𝒳 → 𝒵 → ℝ)
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd)
    {h : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hh : condExpOp μX PZ g₀ hg₀ h = condExpY PZ PXYZ hPZ_map hCY hY_bdd) :
    ‖leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex‖ ≤ ‖h‖ :=
  ContinuousLinearMap.norm_leastNormSolution_le _ _ hex hh

/-- Uniqueness of `leastNormNPIV`. -/
theorem leastNormNPIV_unique (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] (g₀ : 𝒳 → 𝒵 → ℝ)
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hPZ_map : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd)
    {h₁ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hh₁ : condExpOp μX PZ g₀ hg₀ h₁ = condExpY PZ PXYZ hPZ_map hCY hY_bdd)
    (hmin : ∀ h, condExpOp μX PZ g₀ hg₀ h = condExpY PZ PXYZ hPZ_map hCY hY_bdd → ‖h₁‖ ≤ ‖h‖) :
    h₁ = leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex :=
  ContinuousLinearMap.leastNormSolution_unique _ _ hex hh₁ hmin

end ConditionalExpectationOperators

/-! ### 3. Tikhonov Risks, Estimators, Model Selection, and Structural Assumptions -/

section RisksAndEstimators

variable {𝒳 𝒵 : Type*}

/-- Population Tikhonov-regularized objective `E[(Y - (T_g h)(Z))² + α (h(X) - hPrev(X))²]`
(Equations 3 and 11). -/
def popTikhonovRisk [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] (μX : Measure 𝒳)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (α : ℝ) (g : 𝒳 → 𝒵 → ℝ) (hPrev h : 𝒳 → ℝ) : ℝ :=
  ∫ ω, ((ω.2.1 - condExpFn μX g h ω.2.2) ^ 2 + α * (h ω.1 - hPrev ω.1) ^ 2) ∂PXYZ

/-- Definitional formula for `popTikhonovRisk`. -/
theorem popTikhonovRisk_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] (μX : Measure 𝒳)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (α : ℝ) (g : 𝒳 → 𝒵 → ℝ) (hPrev h : 𝒳 → ℝ) :
    popTikhonovRisk μX PXYZ α g hPrev h =
      ∫ ω, ((ω.2.1 - condExpFn μX g h ω.2.2) ^ 2 + α * (h ω.1 - hPrev ω.1) ^ 2) ∂PXYZ := by
  rfl

/-- Marginal distribution of `Z` agrees with `PZ` when `(X, Z)` has law `jointXZMeasure`. -/
theorem map_projZ_eq_of_map_projXZ [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
    {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    (hjoint : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.1, ω.2.2)) = jointXZMeasure μX PZ g₀) :
    PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) = PZ := by
  ext s hs
  have hπZ : Measurable (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2) := measurable_snd.comp measurable_snd
  have hπXZ : Measurable (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.1, ω.2.2)) := measurable_fst.prodMk hπZ
  rw [Measure.map_apply hπZ hs, ← jointXZMeasure_map_snd μX PZ hg₀,
    Measure.map_apply measurable_snd hs, ← hjoint, Measure.map_apply hπXZ (measurable_snd hs)]
  rfl

private lemma popTikhonovRisk_eq_const_add_tikhonovResidualObj
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.1, ω.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    (α : ℝ) {hPrev h : 𝒳 → ℝ} (hhP : Measurable hPrev) (hh : Measurable h)
    {C_H : ℝ} (hbP : ∀ x, |hPrev x| ≤ C_H) (hb : ∀ x, |h x| ≤ C_H) :
    let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let T := condExpOp μX PZ g₀ hg₀
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    popTikhonovRisk μX PXYZ α g₀ hPrev h =
      ((∫ ω, (ω.2.1) ^ 2 ∂PXYZ) - ‖condExpY PZ PXYZ hPZ_map hCY hY_bdd‖ ^ 2) +
        ContinuousLinearMap.tikhonovResidualObj T (T h₀) α (toLpX μX PZ hg₀ hhP hbP)
          (toLpX μX PZ hg₀ hh hb) := by
  intro hPZ_map T h₀
  have hPX_prob := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  have hPX_map : PXYZ.map Prod.fst = marginalXMeasure μX PZ g₀ := by
    ext s hs
    have hπXZ : Measurable (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.1, ω.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    rw [Measure.map_apply measurable_fst hs, marginalXMeasure_def,
      Measure.map_apply measurable_fst hs, ← hjoint, Measure.map_apply hπXZ (measurable_fst hs)]
    rfl
  have hY_mem : MemLp (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.1) 2 PXYZ :=
    MemLp.of_bound (measurable_fst.comp measurable_snd).aestronglyMeasurable C_Y
      (hY_bdd.mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h)
  have hTh_mem := memLp_two_condExpFn_of_bdd μX PZ hg₀ hh hb
  have hTh_comp := (memLp_comp_projZ PZ PXYZ hPZ_map (hTh_mem.toLp (condExpFn μX g₀ h))).1
  have hae_Th : (fun ω : 𝒳 × ℝ × 𝒵 ↦
      ((hTh_mem.toLp (condExpFn μX g₀ h) : 𝒵 → ℝ) ω.2.2)) =ᵐ[PXYZ]
      fun ω ↦ condExpFn μX g₀ h ω.2.2 := by
    let N : Set 𝒵 := toMeasurable PZ {z | (hTh_mem.toLp (condExpFn μX g₀ h) : 𝒵 → ℝ) z ≠
      condExpFn μX g₀ h z}
    have hN_null : PZ N = 0 :=
      (measure_toMeasurable _).trans (ae_iff.mp (MemLp.coeFn_toLp hTh_mem))
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_)
      (by
        rw [← Measure.map_apply (measurable_snd.comp measurable_snd)
          (measurableSet_toMeasurable PZ _)]
        change (PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.2)) N = 0
        rw [hPZ_map]; exact hN_null)
    exact subset_toMeasurable PZ _ hω
  have hdiff_mem : MemLp (fun ω : 𝒳 × ℝ × 𝒵 ↦ ω.2.1 - condExpFn μX g₀ h ω.2.2) 2 PXYZ :=
    hY_mem.sub (hTh_comp.ae_eq hae_Th)
  have h1 : Integrable (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.2.1 - condExpFn μX g₀ h ω.2.2) ^ 2) PXYZ := by
    simpa [Real.norm_eq_abs, sq_abs] using hdiff_mem.integrable_sq
  have h2 : Integrable (fun ω : 𝒳 × ℝ × 𝒵 ↦ α * (h ω.1 - hPrev ω.1) ^ 2) PXYZ := by
    refine (integrable_const (|α| * (2 * C_H) ^ 2)).mono'
      ((((hh.comp measurable_fst).sub (hhP.comp measurable_fst)).pow_const 2).const_mul α
        |>.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (h ω.1 - hPrev ω.1))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by linarith [abs_sub (h ω.1) (hPrev ω.1), hb ω.1, hbP ω.1]) 2
  have hterm1 : ∫ ω, (ω.2.1 - condExpFn μX g₀ h ω.2.2) ^ 2 ∂PXYZ =
      ((∫ ω, (ω.2.1) ^ 2 ∂PXYZ) - ‖condExpY PZ PXYZ hPZ_map hCY hY_bdd‖ ^ 2) +
        ‖T (toLpX μX PZ hg₀ hh hb) - T h₀‖ ^ 2 := by
    have hcongr : ∫ ω, (ω.2.1 - condExpFn μX g₀ h ω.2.2) ^ 2 ∂PXYZ =
        ∫ ω, (ω.2.1 - (hTh_mem.toLp (condExpFn μX g₀ h) : 𝒵 → ℝ) ω.2.2) ^ 2 ∂PXYZ :=
      integral_congr_ae (hae_Th.mono fun ω hω ↦ by simp [hω])
    rw [hcongr, integral_sq_sub_condExp_eq PZ PXYZ hPZ_map hCY hY_bdd]
    have hTeq : hTh_mem.toLp (condExpFn μX g₀ h) = T (toLpX μX PZ hg₀ hh hb) := by
      rw [toLpX, condExpOp_toLp μX PZ hg₀ _ hh]
    have hr₀ : condExpY PZ PXYZ hPZ_map hCY hY_bdd = T h₀ :=
      (apply_leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex).symm
    rw [hTeq, hr₀, norm_sub_rev]
  have hterm2 : ∫ ω, (h ω.1 - hPrev ω.1) ^ 2 ∂PXYZ =
      ‖toLpX μX PZ hg₀ hh hb - toLpX μX PZ hg₀ hhP hbP‖ ^ 2 := by
    have hmap_int : ∫ ω : 𝒳 × ℝ × 𝒵, (h ω.1 - hPrev ω.1) ^ 2 ∂PXYZ =
        ∫ x : 𝒳, (h x - hPrev x) ^ 2 ∂(marginalXMeasure μX PZ g₀) := by
      rw [← hPX_map]
      symm
      exact integral_map measurable_fst.aemeasurable
        (((hh.sub hhP).pow_const 2).aestronglyMeasurable)
    have hsub_lp : toLpX μX PZ hg₀ hh hb - toLpX μX PZ hg₀ hhP hbP =
        ((memLp_two_marginalXMeasure_of_bdd μX PZ hg₀ hh hb).sub
          (memLp_two_marginalXMeasure_of_bdd μX PZ hg₀ hhP hbP)).toLp
            (fun x ↦ h x - hPrev x) :=
      (MemLp.toLp_sub _ _).symm
    rw [hmap_int, hsub_lp,
      norm_sq_lp_eq_integral (marginalXMeasure μX PZ g₀) (fun x ↦ h x - hPrev x)]
  rw [popTikhonovRisk_def, integral_add h1 h2, integral_const_mul, hterm1, hterm2,
    ContinuousLinearMap.tikhonovResidualObj_apply]
  ring

/-- Exact bridge relating `popTikhonovRisk` under `g₀` to `ContinuousLinearMap.tikhonovResidualObj`
on `L²(PX)` around `h₀ = leastNormNPIV`. -/
theorem popTikhonovRisk_sub_eq_tikhonovResidualObj_sub
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.1, ω.2.2)) = jointXZMeasure μX PZ g₀)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    (α : ℝ) {hPrev h₁ h₂ : 𝒳 → ℝ}
    (hhP : Measurable hPrev) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {C_H : ℝ} (hbP : ∀ x, |hPrev x| ≤ C_H)
    (hb₁ : ∀ x, |h₁ x| ≤ C_H) (hb₂ : ∀ x, |h₂ x| ≤ C_H) :
    let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let T := condExpOp μX PZ g₀ hg₀
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    popTikhonovRisk μX PXYZ α g₀ hPrev h₁ - popTikhonovRisk μX PXYZ α g₀ hPrev h₂ =
      ContinuousLinearMap.tikhonovResidualObj T (T h₀) α (toLpX μX PZ hg₀ hhP hbP)
        (toLpX μX PZ hg₀ hh₁ hb₁) -
      ContinuousLinearMap.tikhonovResidualObj T (T h₀) α (toLpX μX PZ hg₀ hhP hbP)
        (toLpX μX PZ hg₀ hh₂ hb₂) := by
  intro hPZ_map T h₀
  rw [popTikhonovRisk_eq_const_add_tikhonovResidualObj μX PZ hg₀ PXYZ hjoint hCY hY_bdd hex
      α hhP hh₁ hbP hb₁,
    popTikhonovRisk_eq_const_add_tikhonovResidualObj μX PZ hg₀ PXYZ hjoint hCY hY_bdd hex
      α hhP hh₂ hbP hb₂]
  ring

/-- Empirical Tikhonov-regularized risk on sample `ω : Fin n → 𝒳 × ℝ × 𝒵`
(Equations 5, 9, 10, and 12). -/
def empTikhonovRisk [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ} (ω : Fin n → 𝒳 × ℝ × 𝒵)
    (α : ℝ) (g : 𝒳 → 𝒵 → ℝ) (hPrev h : 𝒳 → ℝ) : ℝ :=
  ProbabilityTheory.empiricalExpectation ω
    (fun p ↦ (p.2.1 - condExpFn μX g h p.2.2) ^ 2 + α * (h p.1 - hPrev p.1) ^ 2)

/-- Definitional formula for `empTikhonovRisk`. -/
theorem empTikhonovRisk_def [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ} (ω : Fin n → 𝒳 × ℝ × 𝒵)
    (α : ℝ) (g : 𝒳 → 𝒵 → ℝ) (hPrev h : 𝒳 → ℝ) :
    empTikhonovRisk μX ω α g hPrev h =
      ProbabilityTheory.empiricalExpectation ω
        (fun p ↦ (p.2.1 - condExpFn μX g h p.2.2) ^ 2 + α * (h p.1 - hPrev p.1) ^ 2) := by
  rfl

/-- `hHat` is an empirical Tikhonov minimizer over `ℋ` centered at `hPrev`. -/
@[expose] def IsEmpTikhonovMinimizer [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ}
    (ω : Fin n → 𝒳 × ℝ × 𝒵) (α : ℝ) (g : 𝒳 → 𝒵 → ℝ) (ℋ : Set (𝒳 → ℝ))
    (hPrev hHat : 𝒳 → ℝ) : Prop :=
  hHat ∈ ℋ ∧ ∀ h ∈ ℋ, empTikhonovRisk μX ω α g hPrev hHat ≤ empTikhonovRisk μX ω α g hPrev h

/-- Definitional expansion of `IsEmpTikhonovMinimizer`. -/
theorem isEmpTikhonovMinimizer_def [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ}
    (ω : Fin n → 𝒳 × ℝ × 𝒵) (α : ℝ) (g : 𝒳 → 𝒵 → ℝ) (ℋ : Set (𝒳 → ℝ))
    (hPrev hHat : 𝒳 → ℝ) :
    IsEmpTikhonovMinimizer μX ω α g ℋ hPrev hHat =
      (hHat ∈ ℋ ∧ ∀ h ∈ ℋ,
        empTikhonovRisk μX ω α g hPrev hHat ≤ empTikhonovRisk μX ω α g hPrev h) :=
  rfl

/-- Characterization of `IsEmpTikhonovMinimizer`. -/
@[grind =]
theorem isEmpTikhonovMinimizer_iff [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ}
    {ω : Fin n → 𝒳 × ℝ × 𝒵} {α : ℝ} {g : 𝒳 → 𝒵 → ℝ} {ℋ : Set (𝒳 → ℝ)}
    {hPrev hHat : 𝒳 → ℝ} :
    IsEmpTikhonovMinimizer μX ω α g ℋ hPrev hHat ↔
      hHat ∈ ℋ ∧ ∀ h ∈ ℋ, empTikhonovRisk μX ω α g hPrev hHat ≤ empTikhonovRisk μX ω α g hPrev h :=
  Iff.rfl

/-- Sequence of iterative RDIV estimators `hHat : ℕ → 𝒳 → ℝ` with `hHat 0 = 0` and each
`hHat (m + 1)` minimizing the empirical Tikhonov risk around `hHat m` (Algorithm 3). -/
@[expose] def IsEmpIterTikhonovSeq [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ}
    (ω : Fin n → 𝒳 × ℝ × 𝒵) (α : ℝ) (g : 𝒳 → 𝒵 → ℝ) (ℋ : Set (𝒳 → ℝ))
    (hHat : ℕ → 𝒳 → ℝ) : Prop :=
  hHat 0 = 0 ∧ ∀ m : ℕ, IsEmpTikhonovMinimizer μX ω α g ℋ (hHat m) (hHat (m + 1))

/-- Definitional expansion of `IsEmpIterTikhonovSeq`. -/
theorem isEmpIterTikhonovSeq_def [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ}
    (ω : Fin n → 𝒳 × ℝ × 𝒵) (α : ℝ) (g : 𝒳 → 𝒵 → ℝ) (ℋ : Set (𝒳 → ℝ))
    (hHat : ℕ → 𝒳 → ℝ) :
    IsEmpIterTikhonovSeq μX ω α g ℋ hHat =
      (hHat 0 = 0 ∧ ∀ m : ℕ, IsEmpTikhonovMinimizer μX ω α g ℋ (hHat m) (hHat (m + 1))) :=
  rfl

/-- Characterization of `IsEmpIterTikhonovSeq`. -/
@[grind =]
theorem isEmpIterTikhonovSeq_iff [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ}
    {ω : Fin n → 𝒳 × ℝ × 𝒵} {α : ℝ} {g : 𝒳 → 𝒵 → ℝ} {ℋ : Set (𝒳 → ℝ)}
    {hHat : ℕ → 𝒳 → ℝ} :
    IsEmpIterTikhonovSeq μX ω α g ℋ hHat ↔
      hHat 0 = 0 ∧ ∀ m : ℕ, IsEmpTikhonovMinimizer μX ω α g ℋ (hHat m) (hHat (m + 1)) :=
  Iff.rfl

/-- Extended-real negative log-likelihood value `-log u ∈ (-∞, +∞]` for a single observation,
taking `+∞` (`⊤`) whenever `u ≤ 0` so zero-valued densities never receive spurious finite loss
from `Real.log 0 = 0`. -/
def negLogLikVal (u : ℝ) : EReal :=
  if 0 < u then ((-Real.log u : ℝ) : EReal) else ⊤

/-- Definitional formula for `negLogLikVal`. -/
theorem negLogLikVal_def (u : ℝ) :
    negLogLikVal u = if 0 < u then ((-Real.log u : ℝ) : EReal) else ⊤ := by
  rfl

/-- Evaluation of `negLogLikVal` at a strictly positive real argument. -/
@[simp]
theorem negLogLikVal_of_pos {u : ℝ} (hu : 0 < u) :
    negLogLikVal u = ((-Real.log u : ℝ) : EReal) := by
  simp [negLogLikVal, hu]

/-- Evaluation of `negLogLikVal` at a nonpositive real argument (`⊤`). -/
@[simp]
theorem negLogLikVal_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    negLogLikVal u = ⊤ := by
  simp [negLogLikVal, hu]

/-- `negLogLikVal` never evaluates to `⊥`. -/
theorem negLogLikVal_ne_bot (u : ℝ) : negLogLikVal u ≠ ⊥ := by
  by_cases hu : 0 < u
  · simp [hu]
  · simp [not_lt.mp hu]

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all

private lemma finset_sum_negLogLikVal_ne_bot {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, negLogLikVal (f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (negLogLikVal_ne_bot (f a)) ih

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

/-- Extended-real empirical negative log-likelihood `E_n[-log g(X | Z)]` taking values in
`EReal = [-∞, +∞]`, evaluating to `⊤` whenever `g (ω i).1 (ω i).2 ≤ 0` for some `i`
(Equation 4). -/
def empNegLogLik {n : ℕ} (ω : Fin n → 𝒳 × 𝒵) (g : 𝒳 → 𝒵 → ℝ) : EReal :=
  Real.toEReal (n : ℝ)⁻¹ * ∑ i : Fin n, negLogLikVal (g (ω i).1 (ω i).2)

/-- Definitional formula for `empNegLogLik`. -/
theorem empNegLogLik_def {n : ℕ} (ω : Fin n → 𝒳 × 𝒵) (g : 𝒳 → 𝒵 → ℝ) :
    empNegLogLik ω g = Real.toEReal (n : ℝ)⁻¹ * ∑ i : Fin n, negLogLikVal (g (ω i).1 (ω i).2) := by
  rfl

/-- When `g` is strictly positive on every sample point `(ω i).1, (ω i).2`, `empNegLogLik`
coincides with the coerced real empirical expectation `E_n[-log g(X | Z)]`. -/
theorem empNegLogLik_eq_coe_empiricalExpectation {n : ℕ} (ω : Fin n → 𝒳 × 𝒵)
    {g : 𝒳 → 𝒵 → ℝ} (hg_pos : ∀ i : Fin n, 0 < g (ω i).1 (ω i).2) :
    empNegLogLik ω g =
      ((ProbabilityTheory.empiricalExpectation ω (fun p ↦ -Real.log (g p.1 p.2)) : ℝ) : EReal) := by
  rw [empNegLogLik_def, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
  have hsum : ∑ i : Fin n, negLogLikVal (g (ω i).1 (ω i).2) =
      ((∑ i : Fin n, -Real.log (g (ω i).1 (ω i).2) : ℝ) : EReal) := by
    rw [Finset.sum_congr rfl (fun i _ ↦ negLogLikVal_of_pos (hg_pos i))]
    exact ereal_coe_sum Finset.univ (fun i ↦ -Real.log (g (ω i).1 (ω i).2))
  rw [hsum]
  exact (EReal.coe_mul (n : ℝ)⁻¹ (∑ i : Fin n, -Real.log (g (ω i).1 (ω i).2))).symm

/-- When `0 < n` and `g` vanishes or is nonpositive at some sample point, `empNegLogLik` evaluates
to `⊤` (`+∞`). -/
theorem empNegLogLik_eq_top_of_exists_nonpos {n : ℕ} (hn : 0 < n) (ω : Fin n → 𝒳 × 𝒵)
    {g : 𝒳 → 𝒵 → ℝ} (hnonpos : ∃ i : Fin n, g (ω i).1 (ω i).2 ≤ 0) :
    empNegLogLik ω g = ⊤ := by
  obtain ⟨i₀, hi₀⟩ := hnonpos
  rw [empNegLogLik_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    negLogLikVal_of_nonpos hi₀,
    EReal.top_add_of_ne_bot (finset_sum_negLogLikVal_ne_bot _ _)]
  exact EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hn)))

/-- For `0 < n`, `empNegLogLik ω g < ⊤` if and only if `g` is strictly positive on every sample
observation. -/
theorem empNegLogLik_lt_top_iff {n : ℕ} (hn : 0 < n) {ω : Fin n → 𝒳 × 𝒵}
    {g : 𝒳 → 𝒵 → ℝ} :
    empNegLogLik ω g < ⊤ ↔ ∀ i : Fin n, 0 < g (ω i).1 (ω i).2 := by
  refine ⟨fun hlt i ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hle
    have htop := empNegLogLik_eq_top_of_exists_nonpos hn ω ⟨i, not_lt.mp hle⟩
    rw [htop] at hlt
    exact (lt_irrefl (⊤ : EReal)) hlt
  · rw [empNegLogLik_eq_coe_empiricalExpectation ω hpos]
    exact EReal.coe_lt_top _

/-- `gHat` is a conditional maximum likelihood estimator over `𝒢` on sample `ω` (Equation 4),
minimizing the extended-real empirical negative log-likelihood `empNegLogLik`. -/
@[expose] def IsConditionalMLE {n : ℕ} (ω : Fin n → 𝒳 × 𝒵) (𝒢 : Set (𝒳 → 𝒵 → ℝ))
    (gHat : 𝒳 → 𝒵 → ℝ) : Prop :=
  gHat ∈ 𝒢 ∧ ∀ g ∈ 𝒢, empNegLogLik ω gHat ≤ empNegLogLik ω g

/-- Definitional expansion of `IsConditionalMLE`. -/
theorem isConditionalMLE_def {n : ℕ} (ω : Fin n → 𝒳 × 𝒵) (𝒢 : Set (𝒳 → 𝒵 → ℝ))
    (gHat : 𝒳 → 𝒵 → ℝ) :
    IsConditionalMLE ω 𝒢 gHat = (gHat ∈ 𝒢 ∧ ∀ g ∈ 𝒢, empNegLogLik ω gHat ≤ empNegLogLik ω g) :=
  rfl

/-- Characterization of `IsConditionalMLE`. -/
@[grind =]
theorem isConditionalMLE_iff {n : ℕ} {ω : Fin n → 𝒳 × 𝒵} {𝒢 : Set (𝒳 → 𝒵 → ℝ)}
    {gHat : 𝒳 → 𝒵 → ℝ} :
    IsConditionalMLE ω 𝒢 gHat ↔ gHat ∈ 𝒢 ∧ ∀ g ∈ 𝒢, empNegLogLik ω gHat ≤ empNegLogLik ω g :=
  Iff.rfl

/-- Whenever `𝒢` contains at least one candidate positive on every sample observation, any
conditional MLE `gHat` is automatically strictly positive on every sample observation. -/
theorem IsConditionalMLE.pos_of_exists_pos {n : ℕ} {ω : Fin n → 𝒳 × 𝒵}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {gHat : 𝒳 → 𝒵 → ℝ} (hmle : IsConditionalMLE ω 𝒢 gHat)
    (hex : ∃ g ∈ 𝒢, ∀ i : Fin n, 0 < g (ω i).1 (ω i).2) :
    ∀ i : Fin n, 0 < gHat (ω i).1 (ω i).2 := by
  by_cases hn : n = 0
  · subst hn; intro i; exact Fin.elim0 i
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨g, hg, hg_pos⟩ := hex
    have hlt : empNegLogLik ω gHat < ⊤ :=
      lt_of_le_of_lt (hmle.2 g hg) ((empNegLogLik_lt_top_iff hn_pos).mpr hg_pos)
    exact (empNegLogLik_lt_top_iff hn_pos).mp hlt

/-- Whenever `gRef ∈ 𝒢` is positive on every sample observation, any conditional MLE `gHat`
has real empirical negative log-likelihood at most that of `gRef`. -/
theorem IsConditionalMLE.empiricalExpectation_neg_log_le {n : ℕ} {ω : Fin n → 𝒳 × 𝒵}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {gHat gRef : 𝒳 → 𝒵 → ℝ} (hmle : IsConditionalMLE ω 𝒢 gHat)
    (hgRef_mem : gRef ∈ 𝒢) (hgRef_pos : ∀ i : Fin n, 0 < gRef (ω i).1 (ω i).2) :
    ProbabilityTheory.empiricalExpectation ω (fun p ↦ -Real.log (gHat p.1 p.2)) ≤
      ProbabilityTheory.empiricalExpectation ω (fun p ↦ -Real.log (gRef p.1 p.2)) := by
  have hgHat_pos := hmle.pos_of_exists_pos ⟨gRef, hgRef_mem, hgRef_pos⟩
  have hle := hmle.2 gRef hgRef_mem
  rw [empNegLogLik_eq_coe_empiricalExpectation ω hgHat_pos,
    empNegLogLik_eq_coe_empiricalExpectation ω hgRef_pos, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Empirical `χ²`-MLE objective `(1/2) E_n[∫ g(x | Z)² dμX] - E_n[g(X | Z)]`
(Equations 8 and 13). -/
def empChi2MLERisk [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ}
    (ω : Fin n → 𝒳 × 𝒵) (g : 𝒳 → 𝒵 → ℝ) : ℝ :=
  (1 / 2) * ProbabilityTheory.empiricalExpectation ω (fun p ↦ ∫ x, (g x p.2) ^ 2 ∂μX) -
    ProbabilityTheory.empiricalExpectation ω (fun p ↦ g p.1 p.2)

/-- Definitional formula for `empChi2MLERisk`. -/
theorem empChi2MLERisk_def [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ}
    (ω : Fin n → 𝒳 × 𝒵) (g : 𝒳 → 𝒵 → ℝ) :
    empChi2MLERisk μX ω g =
      (1 / 2) * ProbabilityTheory.empiricalExpectation ω (fun p ↦ ∫ x, (g x p.2) ^ 2 ∂μX) -
        ProbabilityTheory.empiricalExpectation ω (fun p ↦ g p.1 p.2) := by
  rfl

/-- `gHat` is a conditional `χ²`-MLE estimator over `𝒢` on sample `ω` (Equations 8 and 13). -/
@[expose] def IsChi2MLE [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ}
    (ω : Fin n → 𝒳 × 𝒵) (𝒢 : Set (𝒳 → 𝒵 → ℝ)) (gHat : 𝒳 → 𝒵 → ℝ) : Prop :=
  gHat ∈ 𝒢 ∧ ∀ g ∈ 𝒢, empChi2MLERisk μX ω gHat ≤ empChi2MLERisk μX ω g

/-- Definitional expansion of `IsChi2MLE`. -/
theorem isChi2MLE_def [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ}
    (ω : Fin n → 𝒳 × 𝒵) (𝒢 : Set (𝒳 → 𝒵 → ℝ)) (gHat : 𝒳 → 𝒵 → ℝ) :
    IsChi2MLE μX ω 𝒢 gHat =
      (gHat ∈ 𝒢 ∧ ∀ g ∈ 𝒢, empChi2MLERisk μX ω gHat ≤ empChi2MLERisk μX ω g) :=
  rfl

/-- Characterization of `IsChi2MLE`. -/
@[grind =]
theorem isChi2MLE_iff [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n : ℕ}
    {ω : Fin n → 𝒳 × 𝒵} {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {gHat : 𝒳 → 𝒵 → ℝ} :
    IsChi2MLE μX ω 𝒢 gHat ↔
      gHat ∈ 𝒢 ∧ ∀ g ∈ 𝒢, empChi2MLERisk μX ω gHat ≤ empChi2MLERisk μX ω g :=
  Iff.rfl

/-- Probability simplex `Θ = {θ : Fin M → ℝ | ∀ j, 0 ≤ θ j ∧ ∑ j, θ j = 1}` (Section 3). -/
@[expose] def IsSimplexWeights {M : ℕ} (θ : Fin M → ℝ) : Prop :=
  (∀ j : Fin M, 0 ≤ θ j) ∧ ∑ j : Fin M, θ j = 1

/-- Definitional expansion of `IsSimplexWeights`. -/
theorem isSimplexWeights_def {M : ℕ} (θ : Fin M → ℝ) :
    IsSimplexWeights θ = ((∀ j : Fin M, 0 ≤ θ j) ∧ ∑ j : Fin M, θ j = 1) :=
  rfl

/-- Characterization of `IsSimplexWeights`. -/
@[grind =]
theorem isSimplexWeights_iff {M : ℕ} {θ : Fin M → ℝ} :
    IsSimplexWeights θ ↔ (∀ j : Fin M, 0 ≤ θ j) ∧ ∑ j : Fin M, θ j = 1 :=
  Iff.rfl

/-- Linear/convex combination `h_θ(x) = ∑ j, θ j * h j x` of `M` candidate functions (Section 3). -/
@[expose] def convexComboFn {M : ℕ} (h : Fin M → 𝒳 → ℝ) (θ : Fin M → ℝ) (x : 𝒳) : ℝ :=
  ∑ j : Fin M, θ j * h j x

/-- Definitional formula for `convexComboFn`. -/
theorem convexComboFn_def {M : ℕ} (h : Fin M → 𝒳 → ℝ) (θ : Fin M → ℝ) (x : 𝒳) :
    convexComboFn h θ x = ∑ j : Fin M, θ j * h j x := by
  rfl

/-- Evaluation rule for `convexComboFn`. -/
@[grind =]
theorem convexComboFn_apply {M : ℕ} (h : Fin M → 𝒳 → ℝ) (θ : Fin M → ℝ) (x : 𝒳) :
    convexComboFn h θ x = ∑ j : Fin M, θ j * h j x := by
  rfl

/-- Best-ERM model selection over `M` candidate models `{h₁, ..., h_M}` on validation sample `ω`
(Algorithm 2, Equation 9). -/
@[expose] def IsBestERM [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n M : ℕ} (ω : Fin n → 𝒳 × ℝ × 𝒵)
    (α : ℝ) (gHat : 𝒳 → 𝒵 → ℝ) (h : Fin M → 𝒳 → ℝ) (jHat : Fin M) : Prop :=
  ∀ j : Fin M, empTikhonovRisk μX ω α gHat 0 (h jHat) ≤ empTikhonovRisk μX ω α gHat 0 (h j)

/-- Definitional expansion of `IsBestERM`. -/
theorem isBestERM_def [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n M : ℕ} (ω : Fin n → 𝒳 × ℝ × 𝒵)
    (α : ℝ) (gHat : 𝒳 → 𝒵 → ℝ) (h : Fin M → 𝒳 → ℝ) (jHat : Fin M) :
    IsBestERM μX ω α gHat h jHat =
      (∀ j : Fin M, empTikhonovRisk μX ω α gHat 0 (h jHat) ≤ empTikhonovRisk μX ω α gHat 0 (h j)) :=
  rfl

/-- Characterization of `IsBestERM`. -/
@[grind =]
theorem isBestERM_iff [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n M : ℕ}
    {ω : Fin n → 𝒳 × ℝ × 𝒵} {α : ℝ} {gHat : 𝒳 → 𝒵 → ℝ} {h : Fin M → 𝒳 → ℝ}
    {jHat : Fin M} :
    IsBestERM μX ω α gHat h jHat ↔
      ∀ j : Fin M, empTikhonovRisk μX ω α gHat 0 (h jHat) ≤ empTikhonovRisk μX ω α gHat 0 (h j) :=
  Iff.rfl

/-- Convex-ERM model selection over simplex weights `Θ` on validation sample `ω`
(Algorithm 2, Equation 10). -/
@[expose] def IsConvexERM [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n M : ℕ} (ω : Fin n → 𝒳 × ℝ × 𝒵)
    (α : ℝ) (gHat : 𝒳 → 𝒵 → ℝ) (h : Fin M → 𝒳 → ℝ) (θHat : Fin M → ℝ) : Prop :=
  IsSimplexWeights θHat ∧
    ∀ θ : Fin M → ℝ, IsSimplexWeights θ →
      empTikhonovRisk μX ω α gHat 0 (convexComboFn h θHat) ≤
        empTikhonovRisk μX ω α gHat 0 (convexComboFn h θ)

/-- Definitional expansion of `IsConvexERM`. -/
theorem isConvexERM_def [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n M : ℕ}
    (ω : Fin n → 𝒳 × ℝ × 𝒵) (α : ℝ) (gHat : 𝒳 → 𝒵 → ℝ) (h : Fin M → 𝒳 → ℝ)
    (θHat : Fin M → ℝ) :
    IsConvexERM μX ω α gHat h θHat =
      (IsSimplexWeights θHat ∧
        ∀ θ : Fin M → ℝ, IsSimplexWeights θ →
          empTikhonovRisk μX ω α gHat 0 (convexComboFn h θHat) ≤
            empTikhonovRisk μX ω α gHat 0 (convexComboFn h θ)) :=
  rfl

/-- Characterization of `IsConvexERM`. -/
@[grind =]
theorem isConvexERM_iff [MeasurableSpace 𝒳] (μX : Measure 𝒳) {n M : ℕ}
    {ω : Fin n → 𝒳 × ℝ × 𝒵} {α : ℝ} {gHat : 𝒳 → 𝒵 → ℝ} {h : Fin M → 𝒳 → ℝ}
    {θHat : Fin M → ℝ} :
    IsConvexERM μX ω α gHat h θHat ↔
      IsSimplexWeights θHat ∧
        ∀ θ : Fin M → ℝ, IsSimplexWeights θ →
          empTikhonovRisk μX ω α gHat 0 (convexComboFn h θHat) ≤
            empTikhonovRisk μX ω α gHat 0 (convexComboFn h θ) :=
  Iff.rfl

/-- `γ`-smoothness condition on `ℋ` (Assumption 15): `‖h - h'‖_∞ ≤ ‖h - h'‖_2^γ` for all
`h, h' ∈ ℋ`. -/
@[expose] def IsGammaSmooth [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵)
    (g₀ : 𝒳 → 𝒵 → ℝ) (ℋ : Set (𝒳 → ℝ)) (γ : ℝ) : Prop :=
  ∀ h ∈ ℋ, ∀ h' ∈ ℋ, ∀ x : 𝒳,
    |h x - h' x| ≤ (ProbabilityTheory.l2Norm (marginalXMeasure μX PZ g₀) (fun y ↦ h y - h' y)) ^ γ

/-- Definitional expansion of `IsGammaSmooth`. -/
theorem isGammaSmooth_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵)
    (g₀ : 𝒳 → 𝒵 → ℝ) (ℋ : Set (𝒳 → ℝ)) (γ : ℝ) :
    IsGammaSmooth μX PZ g₀ ℋ γ =
      (∀ h ∈ ℋ, ∀ h' ∈ ℋ, ∀ x : 𝒳,
        |h x - h' x| ≤
          (ProbabilityTheory.l2Norm (marginalXMeasure μX PZ g₀) (fun y ↦ h y - h' y)) ^ γ) :=
  rfl

/-- Characterization of `IsGammaSmooth`. -/
@[grind =]
theorem isGammaSmooth_iff [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵)
    {g₀ : 𝒳 → 𝒵 → ℝ} {ℋ : Set (𝒳 → ℝ)} {γ : ℝ} :
    IsGammaSmooth μX PZ g₀ ℋ γ ↔
      ∀ h ∈ ℋ, ∀ h' ∈ ℋ, ∀ x : 𝒳,
        |h x - h' x| ≤
          (ProbabilityTheory.l2Norm (marginalXMeasure μX PZ g₀) (fun y ↦ h y - h' y)) ^ γ :=
  Iff.rfl

/-- `γ`-strong convexity of a loss functional `ℒ` at `fStar` with derivative `dℒ`
(Definition 25). -/
@[expose] def IsStronglyConvexLossAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ℒ dℒ : (Ω → ℝ) → Ω → ℝ) (ℱ : Set (Ω → ℝ)) (fStar : Ω → ℝ) (γ : ℝ) : Prop :=
  ∀ f ∈ ℱ, (γ / 2) * (ProbabilityTheory.l2Norm P (fun ω ↦ f ω - fStar ω)) ^ 2 ≤
    ∫ ω, (ℒ f ω - ℒ fStar ω - dℒ fStar ω * (f ω - fStar ω)) ∂P

/-- Definitional expansion of `IsStronglyConvexLossAt`. -/
theorem isStronglyConvexLossAt_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ℒ dℒ : (Ω → ℝ) → Ω → ℝ) (ℱ : Set (Ω → ℝ)) (fStar : Ω → ℝ) (γ : ℝ) :
    IsStronglyConvexLossAt P ℒ dℒ ℱ fStar γ =
      (∀ f ∈ ℱ, (γ / 2) * (ProbabilityTheory.l2Norm P (fun ω ↦ f ω - fStar ω)) ^ 2 ≤
        ∫ ω, (ℒ f ω - ℒ fStar ω - dℒ fStar ω * (f ω - fStar ω)) ∂P) :=
  rfl

/-- Characterization of `IsStronglyConvexLossAt`. -/
@[grind =]
theorem isStronglyConvexLossAt_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℒ dℒ : (Ω → ℝ) → Ω → ℝ} {ℱ : Set (Ω → ℝ)} {fStar : Ω → ℝ} {γ : ℝ} :
    IsStronglyConvexLossAt P ℒ dℒ ℱ fStar γ ↔
      ∀ f ∈ ℱ, (γ / 2) * (ProbabilityTheory.l2Norm P (fun ω ↦ f ω - fStar ω)) ^ 2 ≤
        ∫ ω, (ℒ f ω - ℒ fStar ω - dℒ fStar ω * (f ω - fStar ω)) ∂P :=
  Iff.rfl

end RisksAndEstimators

/-! ### 4. Auxiliary Algebraic Root Bound (Lemma 32) -/

section AuxiliaryAlgebra

/-- Algebraic self-bounding root inequality: if `x : ℝ` satisfies
`x ^ 2 ≤ c₁ + c₂ * x ^ γ₁ + c₃ * x ^ γ₂` with `c₁, c₂, c₃ ≥ 0` and `0 ≤ γ₁, γ₂ ≤ 1`, then
`x ≤ 3 * max (√c₁) (max (c₂ ^ (1 / (2 - γ₁))) (c₃ ^ (1 / (2 - γ₂))))`. -/
theorem le_three_mul_max_of_sq_le_add_rpow {x c₁ c₂ c₃ γ₁ γ₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hγ₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (hγ₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1)
    (hineq : x ^ 2 ≤ c₁ + c₂ * x ^ γ₁ + c₃ * x ^ γ₂) :
    x ≤ 3 * max (Real.sqrt c₁) (max (c₂ ^ (1 / (2 - γ₁))) (c₃ ^ (1 / (2 - γ₂)))) := by
  let M : ℝ := max (Real.sqrt c₁) (max (c₂ ^ (1 / (2 - γ₁))) (c₃ ^ (1 / (2 - γ₂))))
  by_contra hlt
  push Not at hlt
  have hM_nn : 0 ≤ M := le_trans (Real.sqrt_nonneg c₁) (le_max_left _ _)
  have hx_pos : 0 < x := lt_of_le_of_lt (by positivity) hlt
  have hsqrt_le : Real.sqrt c₁ ≤ x / 3 := by
    have : Real.sqrt c₁ ≤ M := le_max_left _ _
    linarith
  have hc₁_le : c₁ ≤ x ^ 2 / 9 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg c₁) hsqrt_le 2
    rw [Real.sq_sqrt hc₁] at hsq
    linarith [show (x / 3) ^ 2 = x ^ 2 / 9 by ring]
  have hterm_bound : ∀ {c γ : ℝ}, 0 ≤ c → 0 ≤ γ → γ ≤ 1 → c ^ (1 / (2 - γ)) ≤ M →
      c * x ^ γ ≤ x ^ 2 / 3 := by
    intro c γ hc _hγ0 hγ1 hcM
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_mul]; positivity
    · have hexp_pos : 0 < 2 - γ := by linarith
      have hc_le_div : c ^ (1 / (2 - γ)) ≤ x / 3 := by linarith
      have hc_pow : c ≤ (x / 3) ^ (2 - γ) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hc _) hc_le_div hexp_pos.le
        rwa [← Real.rpow_mul hc, one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h1
      have h3_ge : (3 : ℝ) ≤ (3 : ℝ) ^ (2 - γ) := by
        calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
          _ ≤ (3 : ℝ) ^ (2 - γ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hx2_eq : (x / 3) ^ (2 - γ) * x ^ γ = x ^ 2 / (3 : ℝ) ^ (2 - γ) := by
        rw [Real.div_rpow hx_pos.le (by norm_num), div_mul_eq_mul_div,
          ← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_two]
      calc c * x ^ γ
          ≤ (x / 3) ^ (2 - γ) * x ^ γ :=
            mul_le_mul_of_nonneg_right hc_pow (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ 2 / (3 : ℝ) ^ (2 - γ) := hx2_eq
        _ ≤ x ^ 2 / 3 := div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) h3_ge
  have hc₂_le : c₂ * x ^ γ₁ ≤ x ^ 2 / 3 :=
    hterm_bound hc₂ hγ₁.1 hγ₁.2 ((le_max_left _ _).trans (le_max_right _ _))
  have hc₃_le : c₃ * x ^ γ₂ ≤ x ^ 2 / 3 :=
    hterm_bound hc₃ hγ₂.1 hγ₂.2 ((le_max_right _ _).trans (le_max_right _ _))
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  linarith

end AuxiliaryAlgebra

end Papers.arxiv_2403_04236

