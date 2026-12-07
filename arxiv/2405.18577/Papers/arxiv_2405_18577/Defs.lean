module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao
   Yang, "Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex
   Functions", arXiv:2405.18577, https://arxiv.org/abs/2405.18577. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Definitions, Algorithms, and Assumptions for SMAG on DMax, DWC, and WCSC Problems

Core definitions for Hu--Qi--Lu--Yang (`arXiv:2405.18577v4`, `SLDC_arxiv_v3.tex`):

1. **Problem objectives and Moreau smoothing** (`prob:dmax`, `prob:dwc`, `prob:minmax`):
   max-structured component envelopes `dmaxPhi`, difference objective `dmaxObj`, unique maximizer
   selector `uniqueArgmax`, Moreau envelope difference `moreauApprox`, and exact difference of
   proximal-gradient fields `moreauApproxGrad`.
2. **Fréchet subdifferential and criticality** (`def:subgrad`, `def:nearly_eps_critical`):
   Riesz-identified Fréchet subdifferential `frechetSubgradSet`, nearly `ε`-critical points
   `IsNearlyEpsCritical` for DMax/DWC differences, and nearly `ε`-stationary points
   `IsNearlyEpsStationary` for WCSC min-max problems.
3. **Single-loop SMAG algorithms** (`algo:1`, `algo:2`, `algo:3`):
   recursive trajectory constructors `smagIter` (Algorithm 1 for DMax), `smagDWCIter` (Algorithm 2
   for DWC), `smagWCSCIter` (Algorithm 3 for WCSC min-max), and uniform index probability measure
   `unifFinMeasure` over `Fin T`.
4. **Standing assumptions** (`ass:1`, `ass:2`, `ass:3`):
   `DMaxAssumptions`, `DWCAssumptions`, and `WCSCAssumptions` capturing weak convexity, strong
   concavity, partial-gradient Lipschitzness, Moreau lower boundedness, and i.i.d. unbiased
   second-moment-bounded stochastic subgradient/gradient estimators.

## Main declarations

- `dmaxPhi`, `dmaxObj`, `uniqueArgmax`, `moreauApprox`, `moreauApproxGrad`
- `frechetSubgradSet`, `IsNearlyEpsCritical`, `IsNearlyEpsStationary`
- `SMAGIterate`, `smagIter`, `DWCIterate`, `smagDWCIter`, `WCSCIterate`, `smagWCSCIter`,
  `unifFinMeasure`
- `DMaxAssumptions`, `DWCAssumptions`, `WCSCAssumptions`

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v4`):
- `\label{prob:dmax}`, `\label{prob:minmax}`: `dmaxPhi`, `dmaxObj`,
  `moreauApprox`, `moreauApproxGrad`.
- `Definition` (`def:subgrad`, L373--379): `frechetSubgradSet`.
- `Definition` (`def:nearly_eps_critical`, L401--403): `IsNearlyEpsCritical`,
  `IsNearlyEpsStationary`.
- `\label{algo:1}`, `\label{algo:3}`: `smagIter`, `smagDWCIter`,
  `smagWCSCIter`, `unifFinMeasure`.
- `\label{ass:1}`, `\label{ass:3}`: `DMaxAssumptions`, `DWCAssumptions`,
  `WCSCAssumptions`.

## Formalization Notes

None in this definitions module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_18577

/-! ### Problem Objectives, Argmax Selector, and Difference of Moreau Envelopes -/

section Objectives

variable {Hₓ Hᵧ : Type*}

/-- Max-structured envelope `Φ(x) = sup_{y ∈ Y} ϕ(x, y)` from `\label{prob:dmax}`. -/
@[expose] def dmaxPhi (ϕ : Hₓ → Hᵧ → ℝ) (Y : Set Hᵧ) (x : Hₓ) : ℝ := sSup ((ϕ x) '' Y)

/-- Definitional unfolding of `dmaxPhi`. -/
theorem dmaxPhi_def (ϕ : Hₓ → Hᵧ → ℝ) (Y : Set Hᵧ) (x : Hₓ) :
    dmaxPhi ϕ Y x = sSup ((ϕ x) '' Y) := rfl

/-- Evaluation lemma for `dmaxPhi` at a maximizer `y ∈ Y`. -/
theorem dmaxPhi_eq_of_isMaxOn {ϕ : Hₓ → Hᵧ → ℝ} {Y : Set Hᵧ} {x : Hₓ} {y : Hᵧ}
    (hy : y ∈ Y) (hmax : IsMaxOn (ϕ x) Y y) :
    dmaxPhi ϕ Y x = ϕ x y :=
  IsGreatest.csSup_eq ⟨⟨y, hy, rfl⟩, fun _ ⟨_, hv, heq⟩ ↦ heq ▸ hmax hv⟩

/-- Difference of max-structured functions `F(x) = Φ(x) - Ψ(x)` from `\label{prob:dmax}`. -/
@[expose] def dmaxObj {H_z : Type*} (ϕ : Hₓ → Hᵧ → ℝ) (ψ : Hₓ → H_z → ℝ)
    (Y : Set Hᵧ) (Z : Set H_z) (x : Hₓ) : ℝ :=
  dmaxPhi ϕ Y x - dmaxPhi ψ Z x

/-- Definitional unfolding of `dmaxObj`. -/
theorem dmaxObj_def {H_z : Type*} (ϕ : Hₓ → Hᵧ → ℝ) (ψ : Hₓ → H_z → ℝ)
    (Y : Set Hᵧ) (Z : Set H_z) (x : Hₓ) :
    dmaxObj ϕ ψ Y Z x = dmaxPhi ϕ Y x - dmaxPhi ψ Z x := rfl

/-- Proof-irrelevant unique maximizer selector `argmax_{y ∈ Y} f(y)` with fallback `y₀`
outside existence-uniqueness. -/
@[expose] def uniqueArgmax (Y : Set Hᵧ) (f : Hᵧ → ℝ) (y₀ : Hᵧ) : Hᵧ :=
  @dite Hᵧ (∃! y, y ∈ Y ∧ IsMaxOn f Y y) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.exists) (fun _ ↦ y₀)

/-- Definitional unfolding of `uniqueArgmax`. -/
theorem uniqueArgmax_def (Y : Set Hᵧ) (f : Hᵧ → ℝ) (y₀ : Hᵧ) :
    uniqueArgmax Y f y₀ =
      @dite Hᵧ (∃! y, y ∈ Y ∧ IsMaxOn f Y y) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.exists) (fun _ ↦ y₀) := rfl

/-- When `f` has a unique maximizer on `Y`, `uniqueArgmax Y f y₀ ∈ Y`. -/
theorem uniqueArgmax_mem {Y : Set Hᵧ} {f : Hᵧ → ℝ} {y₀ : Hᵧ}
    (h : ∃! y, y ∈ Y ∧ IsMaxOn f Y y) : uniqueArgmax Y f y₀ ∈ Y := by
  rw [uniqueArgmax_def, dite_eq_left h]
  exact (Classical.choose_spec h.exists).1

/-- When `f` has a unique maximizer on `Y`, `uniqueArgmax Y f y₀` attains the maximum on `Y`. -/
theorem isMaxOn_uniqueArgmax {Y : Set Hᵧ} {f : Hᵧ → ℝ} {y₀ : Hᵧ}
    (h : ∃! y, y ∈ Y ∧ IsMaxOn f Y y) : IsMaxOn f Y (uniqueArgmax Y f y₀) := by
  rw [uniqueArgmax_def, dite_eq_left h]
  exact (Classical.choose_spec h.exists).2

/-- Any maximizer of `f` on `Y` equals `uniqueArgmax Y f y₀` under existence-uniqueness. -/
theorem eq_uniqueArgmax_of_isMaxOn {Y : Set Hᵧ} {f : Hᵧ → ℝ} {y₀ y : Hᵧ}
    (h : ∃! u, u ∈ Y ∧ IsMaxOn f Y u) (hy : y ∈ Y) (hmax : IsMaxOn f Y y) :
    y = uniqueArgmax Y f y₀ :=
  h.unique ⟨hy, hmax⟩ ⟨uniqueArgmax_mem h, isMaxOn_uniqueArgmax h⟩

/-- Under existence-uniqueness, `uniqueArgmax Y f y₀` is independent of the fallback `y₀`. -/
theorem uniqueArgmax_congr_fallback {Y : Set Hᵧ} {f : Hᵧ → ℝ} (y₀ y₁ : Hᵧ)
    (h : ∃! y, y ∈ Y ∧ IsMaxOn f Y y) : uniqueArgmax Y f y₀ = uniqueArgmax Y f y₁ :=
  eq_uniqueArgmax_of_isMaxOn h (uniqueArgmax_mem h) (isMaxOn_uniqueArgmax h)

end Objectives

section MoreauApprox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth Moreau-envelope difference surrogate `F_γ(x) = Φ_γ(x) - Ψ_γ(x)` from Section 3. -/
@[expose] def moreauApprox (γ : ℝ≥0) (Φ Ψ : H → ℝ) (x : H) : ℝ :=
  TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ x -
    TauCeti.moreauEnvelope (fun z ↦ (Ψ z : EReal)) γ x

omit [InnerProductSpace ℝ H] in
/-- Definitional unfolding of `moreauApprox`. -/
theorem moreauApprox_def (γ : ℝ≥0) (Φ Ψ : H → ℝ) (x : H) :
    moreauApprox γ Φ Ψ x =
      TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ x -
        TauCeti.moreauEnvelope (fun z ↦ (Ψ z : EReal)) γ x := rfl

/-- Moreau-envelope difference gradient field `γ⁻¹ • (prox_{γ Ψ}(x) - prox_{γ Φ}(x))`
matching `∇ Φ_γ(x) - ∇ Ψ_γ(x)`. -/
@[expose] def moreauApproxGrad (γ : ℝ≥0) (Φ Ψ : H → ℝ) (x : H) : H :=
  (γ : ℝ)⁻¹ •
    (TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ x -
      TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x)

/-- Definitional unfolding of `moreauApproxGrad`. -/
theorem moreauApproxGrad_def (γ : ℝ≥0) (Φ Ψ : H → ℝ) (x : H) :
    moreauApproxGrad γ Φ Ψ x =
      (γ : ℝ)⁻¹ •
        (TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ x -
          TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x) := rfl

/-- Cancellation identity rewriting `moreauApproxGrad` as
`γ⁻¹ • (x - prox_{γ Φ}(x)) - γ⁻¹ • (x - prox_{γ Ψ}(x))`. -/
theorem moreauApproxGrad_eq_sub (γ : ℝ≥0) (Φ Ψ : H → ℝ) (x : H) :
    moreauApproxGrad γ Φ Ψ x =
      (γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x) -
        (γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ x) := by
  rw [moreauApproxGrad_def, ← smul_sub]
  congr 1
  abel

end MoreauApprox

/-! ### Fréchet Subdifferential and Nearly ε-Critical / ε-Stationary Points -/

section SubdiffAndCriticality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Riesz-identified general (Fréchet) subdifferential `∂f(x) ⊆ H` for `f : H → ℝ`, defined as
`VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x`. -/
@[expose] def frechetSubgradSet (f : H → ℝ) (x : H) : Set H :=
  VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x

/-- Definitional unfolding of `frechetSubgradSet`. -/
theorem frechetSubgradSet_def (f : H → ℝ) (x : H) :
    frechetSubgradSet f x =
      VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x := rfl

/-- Metric `ε`-`δ` characterization of `frechetSubgradSet` matching `SLDC_arxiv_v3.tex` L376:
`v ∈ ∂f(x)` iff `f(y) ≥ f(x) + ⟪v, y - x⟫ - ε * ‖y - x‖` near `x` for every `ε > 0`. -/
@[simp] theorem mem_frechetSubgradSet_iff {f : H → ℝ} {x v : H} :
    v ∈ frechetSubgradSet f x ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y, ‖y - x‖ < δ →
        f x + ⟪v, y - x⟫ - ε * ‖y - x‖ ≤ f y := by
  rw [frechetSubgradSet_def, VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
    EReal.coe_le_coe_iff, true_and]

/-- **Nearly `ε`-critical point** of `min_x {F(x) := Φ(x) - Ψ(x)}` (Definition 2 of
Yao--Lin--Yang 2022, `SLDC_arxiv_v3.tex` L401--403): random point `x : Ω → H` admits random
`v, x', x'' : Ω → H` with `v(ω) ∈ ∂Φ(x'(ω)) - ∂Ψ(x''(ω))` pointwise and
`max {E‖v‖, E‖x - x'‖, E‖x - x''‖} ≤ ε` (with explicit integrability of the norm bounds). -/
@[expose] def IsNearlyEpsCritical {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ Ψ : H → ℝ) (ε : ℝ) (x : Ω → H) : Prop :=
  0 < ε ∧ ∃ v x' x'' : Ω → H,
    (∀ ω, ∃ g₁ ∈ frechetSubgradSet Φ (x' ω), ∃ g₂ ∈ frechetSubgradSet Ψ (x'' ω),
      v ω = g₁ - g₂) ∧
    Integrable (fun ω ↦ ‖v ω‖) P ∧
    Integrable (fun ω ↦ ‖x ω - x' ω‖) P ∧
    Integrable (fun ω ↦ ‖x ω - x'' ω‖) P ∧
    max (∫ ω, ‖v ω‖ ∂P) (max (∫ ω, ‖x ω - x' ω‖ ∂P) (∫ ω, ‖x ω - x'' ω‖ ∂P)) ≤ ε

/-- Definitional unfolding of `IsNearlyEpsCritical`. -/
theorem isNearlyEpsCritical_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ Ψ : H → ℝ) (ε : ℝ) (x : Ω → H) :
    IsNearlyEpsCritical P Φ Ψ ε x =
      (0 < ε ∧ ∃ v x' x'' : Ω → H,
        (∀ ω, ∃ g₁ ∈ frechetSubgradSet Φ (x' ω), ∃ g₂ ∈ frechetSubgradSet Ψ (x'' ω),
          v ω = g₁ - g₂) ∧
        Integrable (fun ω ↦ ‖v ω‖) P ∧
        Integrable (fun ω ↦ ‖x ω - x' ω‖) P ∧
        Integrable (fun ω ↦ ‖x ω - x'' ω‖) P ∧
        max (∫ ω, ‖v ω‖ ∂P) (max (∫ ω, ‖x ω - x' ω‖ ∂P) (∫ ω, ‖x ω - x'' ω‖ ∂P)) ≤ ε) :=
  rfl

/-- Logical characterization of `IsNearlyEpsCritical`. -/
@[simp] theorem isNearlyEpsCritical_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ Ψ : H → ℝ) (ε : ℝ) (x : Ω → H) :
    IsNearlyEpsCritical P Φ Ψ ε x ↔
      0 < ε ∧ ∃ v x' x'' : Ω → H,
        (∀ ω, ∃ g₁ ∈ frechetSubgradSet Φ (x' ω), ∃ g₂ ∈ frechetSubgradSet Ψ (x'' ω),
          v ω = g₁ - g₂) ∧
        Integrable (fun ω ↦ ‖v ω‖) P ∧
        Integrable (fun ω ↦ ‖x ω - x' ω‖) P ∧
        Integrable (fun ω ↦ ‖x ω - x'' ω‖) P ∧
        max (∫ ω, ‖v ω‖ ∂P) (max (∫ ω, ‖x ω - x' ω‖ ∂P) (∫ ω, ‖x ω - x'' ω‖ ∂P)) ≤ ε :=
  Iff.rfl

/-- **Nearly `ε`-stationary point** of `min_x Φ(x)` (`SLDC_arxiv_v3.tex` L384--396 and
`\label{cor:2}`): random point `x : Ω → H` admits random `v, x' : Ω → H` with
`v(ω) ∈ ∂Φ(x'(ω))` pointwise and `max {E‖v‖, E‖x - x'‖} ≤ ε`. -/
@[expose] def IsNearlyEpsStationary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : H → ℝ) (ε : ℝ) (x : Ω → H) : Prop :=
  0 < ε ∧ ∃ v x' : Ω → H,
    (∀ ω, v ω ∈ frechetSubgradSet Φ (x' ω)) ∧
    Integrable (fun ω ↦ ‖v ω‖) P ∧
    Integrable (fun ω ↦ ‖x ω - x' ω‖) P ∧
    max (∫ ω, ‖v ω‖ ∂P) (∫ ω, ‖x ω - x' ω‖ ∂P) ≤ ε

/-- Definitional unfolding of `IsNearlyEpsStationary`. -/
theorem isNearlyEpsStationary_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : H → ℝ) (ε : ℝ) (x : Ω → H) :
    IsNearlyEpsStationary P Φ ε x =
      (0 < ε ∧ ∃ v x' : Ω → H,
        (∀ ω, v ω ∈ frechetSubgradSet Φ (x' ω)) ∧
        Integrable (fun ω ↦ ‖v ω‖) P ∧
        Integrable (fun ω ↦ ‖x ω - x' ω‖) P ∧
        max (∫ ω, ‖v ω‖ ∂P) (∫ ω, ‖x ω - x' ω‖ ∂P) ≤ ε) := rfl

/-- Logical characterization of `IsNearlyEpsStationary`. -/
@[simp] theorem isNearlyEpsStationary_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : H → ℝ) (ε : ℝ) (x : Ω → H) :
    IsNearlyEpsStationary P Φ ε x ↔
      0 < ε ∧ ∃ v x' : Ω → H,
        (∀ ω, v ω ∈ frechetSubgradSet Φ (x' ω)) ∧
        Integrable (fun ω ↦ ‖v ω‖) P ∧
        Integrable (fun ω ↦ ‖x ω - x' ω‖) P ∧
        max (∫ ω, ‖v ω‖ ∂P) (∫ ω, ‖x ω - x' ω‖ ∂P) ≤ ε := Iff.rfl

/-- Every `IsNearlyEpsStationary` point for `Φ` is `IsNearlyEpsCritical` for `Φ - 0`. -/
theorem IsNearlyEpsStationary.isNearlyEpsCritical_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : H → ℝ} {ε : ℝ} {x : Ω → H}
    (h : IsNearlyEpsStationary P Φ ε x) :
    IsNearlyEpsCritical P Φ (fun _ ↦ 0) ε x := by
  rcases h with ⟨hε, v, x', hv, hiv, hix, hmax⟩
  have h0_mem : ∀ z : H, (0 : H) ∈ frechetSubgradSet (fun _ ↦ (0 : ℝ)) z := fun z ↦
    mem_frechetSubgradSet_iff.2 fun δ hδ ↦ ⟨1, zero_lt_one, fun y _ ↦ by
      simp only [inner_zero_left, add_zero, zero_sub]
      nlinarith [norm_nonneg (y - z)]⟩
  refine ⟨hε, v, x', x, fun ω ↦ ⟨v ω, hv ω, 0, h0_mem (x ω), by simp⟩, hiv, hix, ?_, ?_⟩
  · exact (integrable_zero Ω ℝ P).congr (Eventually.of_forall fun ω ↦ by simp)
  · simpa only [sub_self, norm_zero, integral_zero] using
      max_le (le_trans (le_max_left _ _) hmax) (max_le (le_trans (le_max_right _ _) hmax) hε.le)

end SubdiffAndCriticality

/-! ### SMAG Iterates (Algorithms 1, 2, 3) and Uniform Output Index Measure -/

section Algorithms

/-- One iterate of Algorithm 1: primal `x`, auxiliary Moreau iterates `xPhi`,
`xPsi`, dual iterates `y`, `z`, and gradient estimator `grad`. -/
structure SMAGIterate (Hₓ Hᵧ H_z : Type*) where
  /-- Outer primal iterate `x_t`. -/
  x : Hₓ
  /-- Lower-branch proximal estimator `x_ϕ^t`. -/
  xPhi : Hₓ
  /-- Upper-branch proximal estimator `x_ψ^t`. -/
  xPsi : Hₓ
  /-- Lower-branch dual iterate `y_t`. -/
  y : Hᵧ
  /-- Upper-branch dual iterate `z_t`. -/
  z : H_z
  /-- Stochastic Moreau gradient estimator `G_t` (zero at `t = 0`, `G_{t+1}` for `t + 1`). -/
  grad : Hₓ

/-- Single stochastic update step of Algorithm 1 (`\label{algo:1}`, lines 4--9 of the loop). -/
@[expose] noncomputable def smagStep {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (s : SMAGIterate Hₓ Hᵧ H_z) (η : Ξ) : SMAGIterate Hₓ Hᵧ H_z :=
  let xPhiNext := s.xPhi - η₁ • (gPhiX s.xPhi s.y η + (γ : ℝ)⁻¹ • (s.xPhi - s.x))
  let yNext := Optimization.metricProj Y (s.y + η₁ • gPhiY s.xPhi s.y η)
  let xPsiNext := s.xPsi - η₁ • (gPsiX s.xPsi s.z η + (γ : ℝ)⁻¹ • (s.xPsi - s.x))
  let zNext := Optimization.metricProj Z (s.z + η₁ • gPsiZ s.xPsi s.z η)
  let gNext := (γ : ℝ)⁻¹ • (s.x - xPhiNext) - (γ : ℝ)⁻¹ • (s.x - xPsiNext)
  { x := s.x - η₀ • gNext
    xPhi := xPhiNext
    xPsi := xPsiNext
    y := yNext
    z := zNext
    grad := gNext }

/-- Trajectory generated by Algorithm 1 from deterministic initial point
`(x₀, xPhi₀, xPsi₀, y₀, z₀)` and stochastic noise sequence `ξ : ℕ → Ω → Ξ`. -/
@[expose] noncomputable def smagIter {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) (z₀ : H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (ξ : ℕ → Ω → Ξ) : ℕ → Ω → SMAGIterate Hₓ Hᵧ H_z
  | 0, _ => ⟨x₀, xPhi₀, xPsi₀, y₀, z₀, 0⟩
  | t + 1, ω => smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ
      (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ t ω) (ξ t ω)

@[simp] theorem smagIter_zero {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) (z₀ : H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ 0 ω =
      ⟨x₀, xPhi₀, xPsi₀, y₀, z₀, 0⟩ := rfl

@[simp] theorem smagIter_succ {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) (z₀ : H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ (t + 1) ω =
      smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ
        (smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ t ω) (ξ t ω) := rfl

/-- Evaluation lemmas for the components of `smagStep`. -/
@[simp] theorem smagStep_xPhi {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (s : SMAGIterate Hₓ Hᵧ H_z) (η : Ξ) :
    (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η).xPhi =
      s.xPhi - η₁ • (gPhiX s.xPhi s.y η + (γ : ℝ)⁻¹ • (s.xPhi - s.x)) := rfl

@[simp] theorem smagStep_y {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (s : SMAGIterate Hₓ Hᵧ H_z) (η : Ξ) :
    (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η).y =
      Optimization.metricProj Y (s.y + η₁ • gPhiY s.xPhi s.y η) := rfl

@[simp] theorem smagStep_xPsi {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (s : SMAGIterate Hₓ Hᵧ H_z) (η : Ξ) :
    (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η).xPsi =
      s.xPsi - η₁ • (gPsiX s.xPsi s.z η + (γ : ℝ)⁻¹ • (s.xPsi - s.x)) := rfl

@[simp] theorem smagStep_z {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (s : SMAGIterate Hₓ Hᵧ H_z) (η : Ξ) :
    (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η).z =
      Optimization.metricProj Z (s.z + η₁ • gPsiZ s.xPsi s.z η) := rfl

@[simp] theorem smagStep_grad {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (s : SMAGIterate Hₓ Hᵧ H_z) (η : Ξ) :
    (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η).grad =
      (γ : ℝ)⁻¹ • (s.x - (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η).xPhi) -
        (γ : ℝ)⁻¹ • (s.x - (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η).xPsi) := rfl

@[simp] theorem smagStep_x {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (s : SMAGIterate Hₓ Hᵧ H_z) (η : Ξ) :
    (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η).x =
      s.x - η₀ • (smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η).grad := rfl

/-- Cancellation identity `G_{t+1} = γ⁻¹ • (x_ψ^{t+1} - x_ϕ^{t+1})` from `SLDC_arxiv_v3.tex`
L1038. -/
theorem smagStep_grad_eq {Hₓ Hᵧ H_z Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (s : SMAGIterate Hₓ Hᵧ H_z) (η : Ξ) :
    let next := smagStep Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ s η
    next.grad = (γ : ℝ)⁻¹ • (next.xPsi - next.xPhi) := by
  dsimp only
  rw [smagStep_grad, ← smul_sub]
  congr 1
  abel

/-- One iterate of Algorithm 2 (`\label{algo:2}` for DWC optimization): `x_t`, `x_ϕ^t`, `x_ψ^t`,
and `G_t`. -/
structure DWCIterate (Hₓ : Type*) where
  /-- Outer primal iterate `x_t`. -/
  x : Hₓ
  /-- First Moreau proximal estimator `x_ϕ^t`. -/
  xPhi : Hₓ
  /-- Second Moreau proximal estimator `x_ψ^t`. -/
  xPsi : Hₓ
  /-- Moreau gradient estimator `G_t`. -/
  grad : Hₓ

/-- Single stochastic update step of Algorithm 2 (`\label{algo:2}`, lines 2--5). -/
@[expose] noncomputable def smagDWCStep {Hₓ Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (gPhi gPsi : Hₓ → Ξ → Hₓ) (s : DWCIterate Hₓ) (η : Ξ) :
    DWCIterate Hₓ :=
  let xPhiNext := s.xPhi - η₁ • (gPhi s.xPhi η + (γ : ℝ)⁻¹ • (s.xPhi - s.x))
  let xPsiNext := s.xPsi - η₁ • (gPsi s.xPsi η + (γ : ℝ)⁻¹ • (s.xPsi - s.x))
  let gNext := (γ : ℝ)⁻¹ • (xPsiNext - xPhiNext)
  { x := s.x - η₀ • gNext
    xPhi := xPhiNext
    xPsi := xPsiNext
    grad := gNext }

/-- Trajectory generated by Algorithm 2. -/
@[expose] noncomputable def smagDWCIter {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ)
    (gPhi gPsi : Hₓ → Ξ → Hₓ) (ξ : ℕ → Ω → Ξ) : ℕ → Ω → DWCIterate Hₓ
  | 0, _ => ⟨x₀, xPhi₀, xPsi₀, 0⟩
  | t + 1, ω => smagDWCStep γ η₀ η₁ gPhi gPsi (smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ t ω)
      (ξ t ω)

@[simp] theorem smagDWCIter_zero {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ)
    (gPhi gPsi : Hₓ → Ξ → Hₓ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ 0 ω = ⟨x₀, xPhi₀, xPsi₀, 0⟩ := rfl

@[simp] theorem smagDWCIter_succ {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ)
    (gPhi gPsi : Hₓ → Ξ → Hₓ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ (t + 1) ω =
      smagDWCStep γ η₀ η₁ gPhi gPsi
        (smagDWCIter γ η₀ η₁ x₀ xPhi₀ xPsi₀ gPhi gPsi ξ t ω) (ξ t ω) := rfl

@[simp] theorem smagDWCStep_xPhi {Hₓ Ξ : Type*} [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (gPhi gPsi : Hₓ → Ξ → Hₓ) (s : DWCIterate Hₓ) (η : Ξ) :
    (smagDWCStep γ η₀ η₁ gPhi gPsi s η).xPhi =
      s.xPhi - η₁ • (gPhi s.xPhi η + (γ : ℝ)⁻¹ • (s.xPhi - s.x)) := rfl

@[simp] theorem smagDWCStep_xPsi {Hₓ Ξ : Type*} [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (gPhi gPsi : Hₓ → Ξ → Hₓ) (s : DWCIterate Hₓ) (η : Ξ) :
    (smagDWCStep γ η₀ η₁ gPhi gPsi s η).xPsi =
      s.xPsi - η₁ • (gPsi s.xPsi η + (γ : ℝ)⁻¹ • (s.xPsi - s.x)) := rfl

@[simp] theorem smagDWCStep_grad {Hₓ Ξ : Type*} [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (gPhi gPsi : Hₓ → Ξ → Hₓ) (s : DWCIterate Hₓ) (η : Ξ) :
    (smagDWCStep γ η₀ η₁ gPhi gPsi s η).grad =
      (γ : ℝ)⁻¹ • ((smagDWCStep γ η₀ η₁ gPhi gPsi s η).xPsi -
        (smagDWCStep γ η₀ η₁ gPhi gPsi s η).xPhi) := rfl

@[simp] theorem smagDWCStep_x {Hₓ Ξ : Type*} [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (gPhi gPsi : Hₓ → Ξ → Hₓ) (s : DWCIterate Hₓ) (η : Ξ) :
    (smagDWCStep γ η₀ η₁ gPhi gPsi s η).x =
      s.x - η₀ • (smagDWCStep γ η₀ η₁ gPhi gPsi s η).grad := rfl

/-- One iterate of Algorithm 3 (`\label{algo:3}` for WCSC min-max optimization):
`x_t`, `x_ϕ^t`, `y_t`, and `G_t`. -/
structure WCSCIterate (Hₓ Hᵧ : Type*) where
  /-- Outer primal iterate `x_t`. -/
  x : Hₓ
  /-- Moreau proximal estimator `x_ϕ^t`. -/
  xPhi : Hₓ
  /-- Dual iterate `y_t`. -/
  y : Hᵧ
  /-- Moreau gradient estimator `G_t`. -/
  grad : Hₓ

/-- Single stochastic update step of Algorithm 3 (`\label{algo:3}`, lines 2--5). -/
@[expose] noncomputable def smagWCSCStep {Hₓ Hᵧ Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (s : WCSCIterate Hₓ Hᵧ) (η : Ξ) : WCSCIterate Hₓ Hᵧ :=
  let xPhiNext := s.xPhi - η₁ • (gPhiX s.xPhi s.y η + (γ : ℝ)⁻¹ • (s.xPhi - s.x))
  let yNext := Optimization.metricProj Y (s.y + η₁ • gPhiY s.xPhi s.y η)
  let gNext := (γ : ℝ)⁻¹ • (s.x - xPhiNext)
  { x := s.x - η₀ • gNext
    xPhi := xPhiNext
    y := yNext
    grad := gNext }

/-- Trajectory generated by Algorithm 3. -/
@[expose] noncomputable def smagWCSCIter {Hₓ Hᵧ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) (y₀ : Hᵧ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (ξ : ℕ → Ω → Ξ) : ℕ → Ω → WCSCIterate Hₓ Hᵧ
  | 0, _ => ⟨x₀, xPhi₀, y₀, 0⟩
  | t + 1, ω => smagWCSCStep Y γ η₀ η₁ gPhiX gPhiY
      (smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ t ω) (ξ t ω)

@[simp] theorem smagWCSCIter_zero {Hₓ Hᵧ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) (y₀ : Hᵧ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ 0 ω = ⟨x₀, xPhi₀, y₀, 0⟩ := rfl

@[simp] theorem smagWCSCIter_succ {Hₓ Hᵧ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) (y₀ : Hᵧ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ (t + 1) ω =
      smagWCSCStep Y γ η₀ η₁ gPhiX gPhiY
        (smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ t ω) (ξ t ω) := rfl

@[simp] theorem smagWCSCStep_xPhi {Hₓ Hᵧ Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (s : WCSCIterate Hₓ Hᵧ) (η : Ξ) :
    (smagWCSCStep Y γ η₀ η₁ gPhiX gPhiY s η).xPhi =
      s.xPhi - η₁ • (gPhiX s.xPhi s.y η + (γ : ℝ)⁻¹ • (s.xPhi - s.x)) := rfl

@[simp] theorem smagWCSCStep_y {Hₓ Hᵧ Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (s : WCSCIterate Hₓ Hᵧ) (η : Ξ) :
    (smagWCSCStep Y γ η₀ η₁ gPhiX gPhiY s η).y =
      Optimization.metricProj Y (s.y + η₁ • gPhiY s.xPhi s.y η) := rfl

@[simp] theorem smagWCSCStep_grad {Hₓ Hᵧ Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (s : WCSCIterate Hₓ Hᵧ) (η : Ξ) :
    (smagWCSCStep Y γ η₀ η₁ gPhiX gPhiY s η).grad =
      (γ : ℝ)⁻¹ • (s.x - (smagWCSCStep Y γ η₀ η₁ gPhiX gPhiY s η).xPhi) := rfl

@[simp] theorem smagWCSCStep_x {Hₓ Hᵧ Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (s : WCSCIterate Hₓ Hᵧ) (η : Ξ) :
    (smagWCSCStep Y γ η₀ η₁ gPhiX gPhiY s η).x =
      s.x - η₀ • (smagWCSCStep Y γ η₀ η₁ gPhiX gPhiY s η).grad := rfl

/-- Uniform probability measure on `Fin T` (`T ≥ 1`) for the randomized output index `t̄` in
Algorithms 1--3 (`SLDC_arxiv_v3.tex` L447, L482, L498). -/
@[expose] noncomputable def unifFinMeasure (T : ℕ) : Measure (Fin T) :=
  ((T : ℝ≥0∞)⁻¹) • Measure.count

/-- Definitional unfolding of `unifFinMeasure`. -/
theorem unifFinMeasure_def (T : ℕ) :
    unifFinMeasure T = ((T : ℝ≥0∞)⁻¹) • Measure.count := rfl

/-- `unifFinMeasure T` is a probability measure whenever `1 ≤ T` (`NeZero T`). -/
theorem isProbabilityMeasure_unifFinMeasure {T : ℕ} (hT : 1 ≤ T) :
    IsProbabilityMeasure (unifFinMeasure T) := by
  constructor
  rw [unifFinMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hT_ne : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact ENNReal.inv_mul_cancel hT_ne (ENNReal.natCast_ne_top T)

/-- Expectation over `unifFinMeasure T` equals the empirical average `T⁻¹ * ∑ k : Fin T, f k`. -/
theorem integral_unifFinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : ℕ) (f : Fin T → E) :
    ∫ k, f k ∂(unifFinMeasure T) = (T : ℝ)⁻¹ • ∑ k : Fin T, f k := by
  rw [unifFinMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_count]

end Algorithms

/-! ### Standing Assumptions 1, 2, and 3 -/

section Assumptions

/-- **Assumption 1** (`\label{ass:1}` in `SLDC_arxiv_v3.tex`, L507--520) together with domain
compactness/convexity and stochastic oracle unbiasedness/measurability. -/
structure DMaxAssumptions
    {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ϕ : Hₓ → Hᵧ → ℝ) (ψ : Hₓ → H_z → ℝ) (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0)
    (δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ)
    (gradPhiY : Hₓ → Hᵧ → Hᵧ) (gradPsiZ : Hₓ → H_z → H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (P : Measure Ω) (ξ : ℕ → Ω → Ξ) (ν : Measure Ξ) : Prop where
  /-- `Y` is nonempty, compact, and convex (`prob:dmax`). -/
  hY_ne : Y.Nonempty
  /-- `Y` is compact (`prob:dmax`). -/
  hY_comp : IsCompact Y
  /-- `Y` is convex (`prob:dmax`). -/
  hY_conv : Convex ℝ Y
  /-- `Z` is nonempty (`prob:dmax`). -/
  hZ_ne : Z.Nonempty
  /-- `Z` is compact (`prob:dmax`). -/
  hZ_comp : IsCompact Z
  /-- `Z` is convex (`prob:dmax`). -/
  hZ_conv : Convex ℝ Z
  /-- Nonnegativity of `δ_ϕ`, `δ_ψ`, `L_ϕyx`, `L_ψzx`, `M`. -/
  hδ_ϕ_nn : 0 ≤ δ_ϕ
  /-- Nonnegativity of `δ_ψ`. -/
  hδ_ψ_nn : 0 ≤ δ_ψ
  /-- Positivity of `μ_ϕ` (`ass:1(ii)`). -/
  hμ_ϕ_pos : 0 < μ_ϕ
  /-- Positivity of `μ_ψ` (`ass:1(ii)`). -/
  hμ_ψ_pos : 0 < μ_ψ
  /-- Nonnegativity of `L_ϕyx`. -/
  hL_ϕyx_nn : 0 ≤ L_ϕyx
  /-- Nonnegativity of `L_ψzx`. -/
  hL_ψzx_nn : 0 ≤ L_ψzx
  /-- Nonnegativity of `M`. -/
  hM_nn : 0 ≤ M
  /-- `ass:1(i)`: `ϕ(·, y)` is `δ_ϕ`-weakly convex for every `y ∈ Y`. -/
  hϕ_wc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConvex δ_ϕ (fun x ↦ ϕ x y)
  /-- `ass:1(i)`: `ψ(·, z)` is `δ_ψ`-weakly convex for every `z ∈ Z`. -/
  hψ_wc : ∀ z ∈ Z, NonsmoothOptimization.IsWeaklyConvex δ_ψ (fun x ↦ ψ x z)
  /-- `ass:1(ii)`: `ϕ(x, ·)` is `μ_ϕ`-strongly concave on `Y`. -/
  hϕ_sc : ∀ x, StrongConcaveOn Y μ_ϕ (ϕ x)
  /-- `ass:1(ii)`: `ψ(x, ·)` is `μ_ψ`-strongly concave on `Z`. -/
  hψ_sc : ∀ x, StrongConcaveOn Z μ_ψ (ψ x)
  /-- `ass:1(iii)`: `ϕ(x, ·)` is differentiable on `Y` with gradient `gradPhiY x y`. -/
  hϕ_derivY : ∀ x, ∀ y ∈ Y, HasGradientAt (ϕ x) (gradPhiY x y) y
  /-- `ass:1(iii)`: `gradPhiY(·, y)` is `L_ϕyx`-Lipschitz in `x`. -/
  hϕ_lipY : ∀ y ∈ Y, ∀ x₁ x₂, ‖gradPhiY x₁ y - gradPhiY x₂ y‖ ≤ L_ϕyx * ‖x₁ - x₂‖
  /-- `ass:1(iii)`: `ψ(x, ·)` is differentiable on `Z` with gradient `gradPsiZ x z`. -/
  hψ_derivZ : ∀ x, ∀ z ∈ Z, HasGradientAt (ψ x) (gradPsiZ x z) z
  /-- `ass:1(iii)`: `gradPsiZ(·, z)` is `L_ψzx`-Lipschitz in `x`. -/
  hψ_lipZ : ∀ z ∈ Z, ∀ x₁ x₂, ‖gradPsiZ x₁ z - gradPsiZ x₂ z‖ ≤ L_ψzx * ‖x₁ - x₂‖
  /-- `ass:1(iv)`: Moreau envelope difference `F_γ` is bounded below by `F_star`. -/
  hF_lb : ∀ x, F_star ≤ moreauApprox γ (dmaxPhi ϕ Y) (dmaxPhi ψ Z) x
  /-- Mutual independence of the per-step stochastic noise sequence `ξ`. -/
  hξ_indep : iIndepFun ξ P
  /-- Common probability law `ν` for each noise `ξ t`. -/
  hξ_law : ∀ t, HasLaw (ξ t) ν P
  /-- Joint measurability of `gPhiX`. -/
  h_meas_gPhiX : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gPhiX p.1.1 p.1.2 p.2)
  /-- Joint measurability of `gPhiY`. -/
  h_meas_gPhiY : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gPhiY p.1.1 p.1.2 p.2)
  /-- Joint measurability of `gPsiX`. -/
  h_meas_gPsiX : Measurable (fun p : (Hₓ × H_z) × Ξ ↦ gPsiX p.1.1 p.1.2 p.2)
  /-- Joint measurability of `gPsiZ`. -/
  h_meas_gPsiZ : Measurable (fun p : (Hₓ × H_z) × Ξ ↦ gPsiZ p.1.1 p.1.2 p.2)
  /-- `gPhiX x y` is an unbiased estimator of a Fréchet subgradient of `ϕ(·, y)` at `x`. -/
  h_unbiased_gPhiX : ∀ x, ∀ y ∈ Y,
    (∫ η, gPhiX x y η ∂ν) ∈ frechetSubgradSet (fun u ↦ ϕ u y) x
  /-- `gPhiY x y` is an unbiased estimator of `gradPhiY x y`. -/
  h_unbiased_gPhiY : ∀ x, ∀ y ∈ Y, ∫ η, gPhiY x y η ∂ν = gradPhiY x y
  /-- `gPsiX x z` is an unbiased estimator of a Fréchet subgradient of `ψ(·, z)` at `x`. -/
  h_unbiased_gPsiX : ∀ x, ∀ z ∈ Z,
    (∫ η, gPsiX x z η ∂ν) ∈ frechetSubgradSet (fun u ↦ ψ u z) x
  /-- `gPsiZ x z` is an unbiased estimator of `gradPsiZ x z`. -/
  h_unbiased_gPsiZ : ∀ x, ∀ z ∈ Z, ∫ η, gPsiZ x z η ∂ν = gradPsiZ x z
  /-- `ass:1(v)`: integrability of `‖gPhiX‖^2`. -/
  h_int_gPhiX : ∀ x, ∀ y ∈ Y, Integrable (fun η ↦ ‖gPhiX x y η‖ ^ 2) ν
  /-- `ass:1(v)`: integrability of `‖gPhiY‖^2`. -/
  h_int_gPhiY : ∀ x, ∀ y ∈ Y, Integrable (fun η ↦ ‖gPhiY x y η‖ ^ 2) ν
  /-- `ass:1(v)`: integrability of `‖gPsiX‖^2`. -/
  h_int_gPsiX : ∀ x, ∀ z ∈ Z, Integrable (fun η ↦ ‖gPsiX x z η‖ ^ 2) ν
  /-- `ass:1(v)`: integrability of `‖gPsiZ‖^2`. -/
  h_int_gPsiZ : ∀ x, ∀ z ∈ Z, Integrable (fun η ↦ ‖gPsiZ x z η‖ ^ 2) ν
  /-- `ass:1(v)`: second moment bound `E‖g̃_ϕ,x‖^2 ≤ M^2`. -/
  h_bd_gPhiX : ∀ x, ∀ y ∈ Y, ∫ η, ‖gPhiX x y η‖ ^ 2 ∂ν ≤ M ^ 2
  /-- `ass:1(v)`: second moment bound `E‖g̃_ϕ,y‖^2 ≤ M^2`. -/
  h_bd_gPhiY : ∀ x, ∀ y ∈ Y, ∫ η, ‖gPhiY x y η‖ ^ 2 ∂ν ≤ M ^ 2
  /-- `ass:1(v)`: second moment bound `E‖g̃_ψ,x‖^2 ≤ M^2`. -/
  h_bd_gPsiX : ∀ x, ∀ z ∈ Z, ∫ η, ‖gPsiX x z η‖ ^ 2 ∂ν ≤ M ^ 2
  /-- `ass:1(v)`: second moment bound `E‖g̃_ψ,z‖^2 ≤ M^2`. -/
  h_bd_gPsiZ : ∀ x, ∀ z ∈ Z, ∫ η, ‖gPsiZ x z η‖ ^ 2 ∂ν ≤ M ^ 2

/-- **Assumption 2** (`\label{ass:2}` in `SLDC_arxiv_v3.tex`, L600--608) for DWC optimization. -/
structure DWCAssumptions
    {Hₓ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ϕ ψ : Hₓ → ℝ) (γ : ℝ≥0) (δ_ϕ δ_ψ F_star M : ℝ)
    (gPhi gPsi : Hₓ → Ξ → Hₓ) (P : Measure Ω) (ξ : ℕ → Ω → Ξ) (ν : Measure Ξ) : Prop where
  /-- Nonnegativity of `δ_ϕ`. -/
  hδ_ϕ_nn : 0 ≤ δ_ϕ
  /-- Nonnegativity of `δ_ψ`. -/
  hδ_ψ_nn : 0 ≤ δ_ψ
  /-- Nonnegativity of `M`. -/
  hM_nn : 0 ≤ M
  /-- `ass:2(i)`: `ϕ` is `δ_ϕ`-weakly convex. -/
  hϕ_wc : NonsmoothOptimization.IsWeaklyConvex δ_ϕ ϕ
  /-- `ass:2(i)`: `ψ` is `δ_ψ`-weakly convex. -/
  hψ_wc : NonsmoothOptimization.IsWeaklyConvex δ_ψ ψ
  /-- `ass:2(ii)`: `F_γ` is bounded below by `F_star`. -/
  hF_lb : ∀ x, F_star ≤ moreauApprox γ ϕ ψ x
  /-- Mutual independence of the stochastic noise sequence `ξ`. -/
  hξ_indep : iIndepFun ξ P
  /-- Common law `ν` for each noise `ξ t`. -/
  hξ_law : ∀ t, HasLaw (ξ t) ν P
  /-- Joint measurability of `gPhi`. -/
  h_meas_gPhi : Measurable (fun p : Hₓ × Ξ ↦ gPhi p.1 p.2)
  /-- Joint measurability of `gPsi`. -/
  h_meas_gPsi : Measurable (fun p : Hₓ × Ξ ↦ gPsi p.1 p.2)
  /-- Unbiasedness of `gPhi x` into `∂ϕ(x)`. -/
  h_unbiased_gPhi : ∀ x, (∫ η, gPhi x η ∂ν) ∈ frechetSubgradSet ϕ x
  /-- Unbiasedness of `gPsi x` into `∂ψ(x)`. -/
  h_unbiased_gPsi : ∀ x, (∫ η, gPsi x η ∂ν) ∈ frechetSubgradSet ψ x
  /-- Integrability of `‖gPhi x‖^2`. -/
  h_int_gPhi : ∀ x, Integrable (fun η ↦ ‖gPhi x η‖ ^ 2) ν
  /-- Integrability of `‖gPsi x‖^2`. -/
  h_int_gPsi : ∀ x, Integrable (fun η ↦ ‖gPsi x η‖ ^ 2) ν
  /-- `ass:2(iii)`: second moment bound `E‖g̃_ϕ(x)‖^2 ≤ M^2`. -/
  h_bd_gPhi : ∀ x, ∫ η, ‖gPhi x η‖ ^ 2 ∂ν ≤ M ^ 2
  /-- `ass:2(iii)`: second moment bound `E‖g̃_ψ(x)‖^2 ≤ M^2`. -/
  h_bd_gPsi : ∀ x, ∫ η, ‖gPsi x η‖ ^ 2 ∂ν ≤ M ^ 2

/-- **Assumption 3** (`\label{ass:3}` in `SLDC_arxiv_v3.tex`, L632--642) for WCSC min-max
optimization. -/
structure WCSCAssumptions
    {Hₓ Hᵧ Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ϕ : Hₓ → Hᵧ → ℝ) (Y : Set Hᵧ) (γ : ℝ≥0)
    (δ_ϕ μ_ϕ L_ϕyx F_star M : ℝ) (gradPhiY : Hₓ → Hᵧ → Hᵧ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (P : Measure Ω) (ξ : ℕ → Ω → Ξ) (ν : Measure Ξ) : Prop where
  /-- `Y` is nonempty, compact, and convex. -/
  hY_ne : Y.Nonempty
  /-- `Y` is compact. -/
  hY_comp : IsCompact Y
  /-- `Y` is convex. -/
  hY_conv : Convex ℝ Y
  /-- Nonnegativity of `δ_ϕ`. -/
  hδ_ϕ_nn : 0 ≤ δ_ϕ
  /-- Positivity of `μ_ϕ`. -/
  hμ_ϕ_pos : 0 < μ_ϕ
  /-- Nonnegativity of `L_ϕyx`. -/
  hL_ϕyx_nn : 0 ≤ L_ϕyx
  /-- Nonnegativity of `M`. -/
  hM_nn : 0 ≤ M
  /-- `ass:3(i)`: `ϕ(·, y)` is `δ_ϕ`-weakly convex for every `y ∈ Y`. -/
  hϕ_wc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConvex δ_ϕ (fun x ↦ ϕ x y)
  /-- `ass:3(i)`: `ϕ(x, ·)` is `μ_ϕ`-strongly concave on `Y`. -/
  hϕ_sc : ∀ x, StrongConcaveOn Y μ_ϕ (ϕ x)
  /-- `ass:3(ii)`: `ϕ(x, ·)` is differentiable on `Y` with gradient `gradPhiY x y`. -/
  hϕ_derivY : ∀ x, ∀ y ∈ Y, HasGradientAt (ϕ x) (gradPhiY x y) y
  /-- `ass:3(ii)`: `gradPhiY(·, y)` is `L_ϕyx`-Lipschitz in `x`. -/
  hϕ_lipY : ∀ y ∈ Y, ∀ x₁ x₂, ‖gradPhiY x₁ y - gradPhiY x₂ y‖ ≤ L_ϕyx * ‖x₁ - x₂‖
  /-- `ass:3(iii)`: Moreau envelope `F_γ = Φ_γ` is bounded below by `F_star`. -/
  hF_lb : ∀ x, F_star ≤ TauCeti.moreauEnvelope (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x
  /-- Mutual independence of `ξ`. -/
  hξ_indep : iIndepFun ξ P
  /-- Common law `ν` for each noise `ξ t`. -/
  hξ_law : ∀ t, HasLaw (ξ t) ν P
  /-- Joint measurability of `gPhiX`. -/
  h_meas_gPhiX : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gPhiX p.1.1 p.1.2 p.2)
  /-- Joint measurability of `gPhiY`. -/
  h_meas_gPhiY : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gPhiY p.1.1 p.1.2 p.2)
  /-- Unbiasedness of `gPhiX x y` into `∂_x ϕ(x, y)`. -/
  h_unbiased_gPhiX : ∀ x, ∀ y ∈ Y,
    (∫ η, gPhiX x y η ∂ν) ∈ frechetSubgradSet (fun u ↦ ϕ u y) x
  /-- Unbiasedness of `gPhiY x y`. -/
  h_unbiased_gPhiY : ∀ x, ∀ y ∈ Y, ∫ η, gPhiY x y η ∂ν = gradPhiY x y
  /-- Integrability of `‖gPhiX‖^2`. -/
  h_int_gPhiX : ∀ x, ∀ y ∈ Y, Integrable (fun η ↦ ‖gPhiX x y η‖ ^ 2) ν
  /-- Integrability of `‖gPhiY‖^2`. -/
  h_int_gPhiY : ∀ x, ∀ y ∈ Y, Integrable (fun η ↦ ‖gPhiY x y η‖ ^ 2) ν
  /-- `ass:3(iv)`: second moment bound `E‖g̃_ϕ,x‖^2 ≤ M^2`. -/
  h_bd_gPhiX : ∀ x, ∀ y ∈ Y, ∫ η, ‖gPhiX x y η‖ ^ 2 ∂ν ≤ M ^ 2
  /-- `ass:3(iv)`: second moment bound `E‖g̃_ϕ,y‖^2 ≤ M^2`. -/
  h_bd_gPhiY : ∀ x, ∀ y ∈ Y, ∫ η, ‖gPhiY x y η‖ ^ 2 ∂ν ≤ M ^ 2

end Assumptions

end Papers.arxiv_2405_18577

end
