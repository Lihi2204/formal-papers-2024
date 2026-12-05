module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Zhao, Shing-Tung Yau, Lars Andersson,
   "A proposal of quasi-local mass for 2-surfaces of timelike mean curvature", arXiv:2407.00593
   (v1), https://arxiv.org/abs/2407.00593. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.00593/README.md.
-/

public import PaperLib.Geometry.Lorentzian.TrappedSurface
public import Papers.arxiv_2407_00593.CanonicalGauge
public import Papers.arxiv_2407_00593.TimelikeFrame
public import Papers.arxiv_2407_00593.TimelikeQLE
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

/-!
# Null-Frame Connection Formula and Horizon Logarithmic Rewrites

This module formalizes the null-frame connection 1-form formula and the exact horizon-limit
logarithmic variable substitutions in Section 3.3 (`subsec:continuity_horizon`, lines 302–322) of
Zhao, Yau, and Andersson (`arXiv:2407.00593v1`):

1. **Null-frame connection 1-form formula (`Main.tex:311`)**
   (`nullMeanCurvatureVec`, `nullConjugateCurvatureVec`,
   `normalConnectionOneForm_nullFrame_timelike`, `normalConnectionOneForm_nullFrame_spacelike`):
   for $H = \frac{\Theta_-}{2} l^+ + \frac{\Theta_+}{2} l^-$ and
   $J = -\frac{\Theta_-}{2} l^+ + \frac{\Theta_+}{2} l^-$ in a metric-compatible ambient connection,
   establishes $\alpha_{J\text{ (tl)} / H\text{ (sl)}}(X) = X(\ln|H|) - X(\ln|\Theta_-|) -
   \frac{1}{2}\langle\overline{\nabla}_X l^-, l^+ \rangle$ in both regimes.
2. **Exact horizon-limit logarithmic rewrites (`Main.tex:308–317`)**
   (`timelikeHorizonLogMinus`, `timelikeHorizonLogPlus`,
   `timelikeHorizonLogMinus_eq_log_sub_angle`, `timelikeHorizonLogPlus_eq_log_add_angle`,
   `timelikeQLE_horizon_logPlus_decomposition`, `timelikeQLE_horizon_logMinus_decomposition`,
   `timelikeOEE_horizon_logMinus_iff`): proves the exact logarithmic rewrites of
   $8\pi\,\mathrm{QLE}^{\mathrm{new}}$ and the optimal embedding equation
   $\nabla\cdot j^{\mathrm{new}}=0$.

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2407.00593»`:

* `nullMeanCurvatureVec`, `nullConjugateCurvatureVec`, `nullMeanCurvatureVec_inner_self`,
  `nullConjugateCurvatureVec_inner_self`, `nullMeanCurvatureVec_inner_conjugate`,
  `normalConnectionOneForm_nullFrame_timelike`, `normalConnectionOneForm_nullFrame_spacelike`.
* `timelikeHorizonLogMinus`, `timelikeHorizonLogPlus`,
  `timelikeHorizonLogMinus_eq_log_sub_angle`, `timelikeHorizonLogPlus_eq_log_add_angle`,
  `timelikeQLE_horizon_logPlus_decomposition`, `timelikeQLE_horizon_logMinus_decomposition`,
  `timelikeOEE_horizon_logMinus_iff`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2407.00593v1`), Section 3.3
(lines 302–322).

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-2407.00593/ErrataWitnesses.lean` for
explicit geometric and manifold counterexamples documenting the typographical slips on lines 161,
311, 316, and 365 of `Main.tex`.
-/

@[expose] public section

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2407_00593

/-! ### 1. Null-Frame Decomposition and Connection 1-Form Formula (`Main.tex:311`) -/

section NullFrameConnection

/-- Mean curvature vector `H = (Θ_- / 2) • l^+ + (Θ_+ / 2) • l^-` in a null normal pair
`(l^+, l^-)`. -/
def nullMeanCurvatureVec {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lPlus lMinus : V) (θPlus θMinus : ℝ) : V :=
  (θMinus / 2) • lPlus + (θPlus / 2) • lMinus

/-- Conjugate mean curvature vector `J = -(Θ_- / 2) • l^+ + (Θ_+ / 2) • l^-` obtained by
reflecting `H` across the ingoing null cone. -/
def nullConjugateCurvatureVec {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lPlus lMinus : V) (θPlus θMinus : ℝ) : V :=
  -(θMinus / 2) • lPlus + (θPlus / 2) • lMinus

/-- Norm squared of `H = (Θ_- / 2) l^+ + (Θ_+ / 2) l^-`: `B(H, H) = -Θ_+ Θ_-`. -/
theorem nullMeanCurvatureVec_inner_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) {lPlus lMinus : V}
    (hnull : TauCeti.Manifold.IsNullNormalPair B lPlus lMinus) (θPlus θMinus : ℝ) :
    B (nullMeanCurvatureVec lPlus lMinus θPlus θMinus)
        (nullMeanCurvatureVec lPlus lMinus θPlus θMinus) =
      -(θPlus * θMinus) := by
  obtain ⟨hplus, hminus, hpm⟩ := (TauCeti.Manifold.isNullNormalPair_iff B lPlus lMinus).mp hnull
  have hmp : B lMinus lPlus = -2 := (hB.eq lMinus lPlus).trans hpm
  simp only [nullMeanCurvatureVec, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hplus, hminus, hpm, hmp]
  ring

/-- Norm squared of `J = -(Θ_- / 2) l^+ + (Θ_+ / 2) l^-`: `B(J, J) = Θ_+ Θ_-`. -/
theorem nullConjugateCurvatureVec_inner_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) {lPlus lMinus : V}
    (hnull : TauCeti.Manifold.IsNullNormalPair B lPlus lMinus) (θPlus θMinus : ℝ) :
    B (nullConjugateCurvatureVec lPlus lMinus θPlus θMinus)
        (nullConjugateCurvatureVec lPlus lMinus θPlus θMinus) =
      θPlus * θMinus := by
  obtain ⟨hplus, hminus, hpm⟩ := (TauCeti.Manifold.isNullNormalPair_iff B lPlus lMinus).mp hnull
  have hmp : B lMinus lPlus = -2 := (hB.eq lMinus lPlus).trans hpm
  simp only [nullConjugateCurvatureVec, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hplus, hminus, hpm, hmp]
  ring

/-- Orthogonality of `H` and `J`: `B(H, J) = 0`. -/
theorem nullMeanCurvatureVec_inner_conjugate {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) {lPlus lMinus : V}
    (hnull : TauCeti.Manifold.IsNullNormalPair B lPlus lMinus) (θPlus θMinus : ℝ) :
    B (nullMeanCurvatureVec lPlus lMinus θPlus θMinus)
        (nullConjugateCurvatureVec lPlus lMinus θPlus θMinus) = 0 := by
  obtain ⟨hplus, hminus, hpm⟩ := (TauCeti.Manifold.isNullNormalPair_iff B lPlus lMinus).mp hnull
  have hmp : B lMinus lPlus = -2 := (hB.eq lMinus lPlus).trans hpm
  simp only [nullMeanCurvatureVec, nullConjugateCurvatureVec, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hplus, hminus, hpm, hmp]
  ring

section CovariantNullConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

omit [VectorBundle ℝ F V] in
private lemma metric_compat_null_self {cov : CovariantDerivative I F V}
    {B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {σ : ∀ x : M, V x} (hσ : MDiff (T% σ)) (hnull : ∀ y, B y (σ y) (σ y) = 0)
    (x : M) (Y : TangentSpace I x) :
    B x (cov σ x Y) (σ x) = 0 := by
  have hd := hcov_metric σ σ x (hσ x) (hσ x) Y
  have hconst : (fun y ↦ B y (σ y) (σ y)) = fun _ ↦ (0 : ℝ) := funext hnull
  rw [hconst, mvfderiv_const, zero_apply, hB_symm x (σ x) (cov σ x Y)] at hd
  linarith

omit [VectorBundle ℝ F V] in
private lemma metric_compat_null_pair {cov : CovariantDerivative I F V}
    {B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {lPlus lMinus : ∀ x : M, V x} (hlPlus : MDiff (T% lPlus)) (hlMinus : MDiff (T% lMinus))
    (hpm : ∀ y, B y (lPlus y) (lMinus y) = -2)
    (x : M) (Y : TangentSpace I x) :
    B x (cov lPlus x Y) (lMinus x) = -B x (cov lMinus x Y) (lPlus x) := by
  have hd := hcov_metric lPlus lMinus x (hlPlus x) (hlMinus x) Y
  have hconst : (fun y ↦ B y (lPlus y) (lMinus y)) = fun _ ↦ (-2 : ℝ) := funext hpm
  rw [hconst, mvfderiv_const, zero_apply, hB_symm x (lPlus x) (cov lMinus x Y)] at hd
  linarith

private lemma cov_nullConj_inner_negMean
    (cov : CovariantDerivative I F V)
    (B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ)
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {lPlus lMinus : ∀ x : M, V x} (hlPlus : MDiff (T% lPlus)) (hlMinus : MDiff (T% lMinus))
    (hnull : ∀ y, TauCeti.Manifold.IsNullNormalPair (B y) (lPlus y) (lMinus y))
    {θPlus θMinus : M → ℝ} (hθPlus : MDiff θPlus) (hθMinus : MDiff θMinus)
    (x : M) (Y : TangentSpace I x) :
    B x (cov (fun y ↦ nullConjugateCurvatureVec (lPlus y) (lMinus y) (θPlus y) (θMinus y)) x Y)
        (-nullMeanCurvatureVec (lPlus x) (lMinus x) (θPlus x) (θMinus x)) =
      -(θPlus x * mvfderiv I θMinus x Y) / 2 +
        (θMinus x * mvfderiv I θPlus x Y) / 2 -
        (θPlus x * θMinus x) / 2 * B x (cov lMinus x Y) (lPlus x) := by
  have hplus_null : ∀ y, B y (lPlus y) (lPlus y) = 0 := fun y ↦
    ((TauCeti.Manifold.isNullNormalPair_iff (B y) (lPlus y) (lMinus y)).mp (hnull y)).1
  have hminus_null : ∀ y, B y (lMinus y) (lMinus y) = 0 := fun y ↦
    ((TauCeti.Manifold.isNullNormalPair_iff (B y) (lPlus y) (lMinus y)).mp (hnull y)).2.1
  have hpm : ∀ y, B y (lPlus y) (lMinus y) = -2 := fun y ↦
    ((TauCeti.Manifold.isNullNormalPair_iff (B y) (lPlus y) (lMinus y)).mp (hnull y)).2.2
  have hmp_x : B x (lMinus x) (lPlus x) = -2 := (hB_symm x (lMinus x) (lPlus x)).trans (hpm x)
  have hf1 : MDiff (fun y ↦ -(θMinus y / 2)) := by
    have h : (fun y ↦ -(θMinus y / 2)) = fun y ↦ (-1 / 2 : ℝ) * θMinus y := by funext y; ring
    rw [h]
    exact fun y ↦ mdifferentiableAt_const.mul (hθMinus y)
  have hf2 : MDiff (fun y ↦ θPlus y / 2) := by
    have h : (fun y ↦ θPlus y / 2) = fun y ↦ (1 / 2 : ℝ) * θPlus y := by funext y; ring
    rw [h]
    exact fun y ↦ mdifferentiableAt_const.mul (hθPlus y)
  have hs1 : MDiff (T% ((fun y ↦ -(θMinus y / 2)) • lPlus)) :=
    mdifferentiable_smul_section hf1 hlPlus
  have hs2 : MDiff (T% ((fun y ↦ θPlus y / 2) • lMinus)) :=
    mdifferentiable_smul_section hf2 hlMinus
  have hJ_eq : (fun y ↦ nullConjugateCurvatureVec (lPlus y) (lMinus y) (θPlus y) (θMinus y)) =
      (fun y ↦ -(θMinus y / 2)) • lPlus + (fun y ↦ θPlus y / 2) • lMinus := rfl
  have hcov_J :
      cov (fun y ↦ nullConjugateCurvatureVec (lPlus y) (lMinus y) (θPlus y) (θMinus y)) x Y =
        (-(θMinus x / 2) • cov lPlus x Y + d% (fun y ↦ -(θMinus y / 2)) x Y • lPlus x) +
          ((θPlus x / 2) • cov lMinus x Y + d% (fun y ↦ θPlus y / 2) x Y • lMinus x) := by
    rw [hJ_eq, cov.isCovariantDerivativeOnUniv.add (hs1 x) (hs2 x), add_apply,
      cov.covariantDerivative_smul_section_apply (hf1 x) (hlPlus x) Y,
      cov.covariantDerivative_smul_section_apply (hf2 x) (hlMinus x) Y]
  have hdf1 : d% (fun y ↦ -(θMinus y / 2)) x Y = -(mvfderiv I θMinus x Y / 2) := by
    have hfun : (fun y ↦ -(θMinus y / 2)) =
        (ContinuousLinearMap.toSpanSingleton ℝ (-1 / 2 : ℝ)) ∘ θMinus := by
      funext y
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    rw [hfun, ContinuousLinearMap.mvfderiv_comp_apply _ (hθMinus x) Y,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hdf2 : d% (fun y ↦ θPlus y / 2) x Y = mvfderiv I θPlus x Y / 2 := by
    have hfun : (fun y ↦ θPlus y / 2) =
        (ContinuousLinearMap.toSpanSingleton ℝ (1 / 2 : ℝ)) ∘ θPlus := by
      funext y
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    rw [hfun, ContinuousLinearMap.mvfderiv_comp_apply _ (hθPlus x) Y,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hp_self : B x (cov lPlus x Y) (lPlus x) = 0 :=
    metric_compat_null_self hB_symm hcov_metric hlPlus hplus_null x Y
  have hm_self : B x (cov lMinus x Y) (lMinus x) = 0 :=
    metric_compat_null_self hB_symm hcov_metric hlMinus hminus_null x Y
  have hpm_cov : B x (cov lPlus x Y) (lMinus x) = -B x (cov lMinus x Y) (lPlus x) :=
    metric_compat_null_pair hB_symm hcov_metric hlPlus hlMinus hpm x Y
  rw [hcov_J, hdf1, hdf2]
  simp only [nullMeanCurvatureVec, neg_add, map_add, map_neg, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hplus_null x, hminus_null x, hpm x, hmp_x, hp_self, hm_self, hpm_cov]
  ring

/-- **Null-frame connection 1-form formula (timelike regime, `Main.tex:311`).** For a future-trapped
or timelike-mean-curvature surface (`Θ_+ < 0`, `Θ_- < 0`) with `|H| = √(Θ_+ Θ_-)`,
`e_J = J / |H|`, and `e_H = -H / |H|`, the connection 1-form `α_J(Y) = B(∇_Y e_J, e_H)` satisfies
`α_J(Y) = Y(ln |H|) - Y(ln |Θ_-|) - (1 / 2) B(∇_Y l^-, l^+)`. -/
theorem normalConnectionOneForm_nullFrame_timelike
    (cov : CovariantDerivative I F V)
    (B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ)
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hB_cont : ∀ x u, Continuous (fun w ↦ B x u w))
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {lPlus lMinus : ∀ x : M, V x} (hlPlus : MDiff (T% lPlus)) (hlMinus : MDiff (T% lMinus))
    (hnull : ∀ y, TauCeti.Manifold.IsNullNormalPair (B y) (lPlus y) (lMinus y))
    {θPlus θMinus : M → ℝ} (hθPlus : MDiff θPlus) (hθMinus : MDiff θMinus)
    (hPlus_neg : ∀ y, θPlus y < 0) (hMinus_neg : ∀ y, θMinus y < 0)
    (x : M) (Y : TangentSpace I x) :
    let absH : M → ℝ := fun y ↦ Real.sqrt (θPlus y * θMinus y)
    let eJ : ∀ y : M, V y := fun y ↦
      (1 / absH y) • nullConjugateCurvatureVec (lPlus y) (lMinus y) (θPlus y) (θMinus y)
    let eH : ∀ y : M, V y := fun y ↦
      (1 / absH y) • (-nullMeanCurvatureVec (lPlus y) (lMinus y) (θPlus y) (θMinus y))
    normalConnectionOneForm I cov B hB_symm hB_cont eJ eH x Y =
      mvfderiv I (fun y ↦ Real.log (absH y)) x Y -
        mvfderiv I (fun y ↦ Real.log |θMinus y|) x Y -
        (1 / 2 : ℝ) * B x (cov lMinus x Y) (lPlus x) := by
  intro absH eJ eH
  have hprod_pos : ∀ y, 0 < θPlus y * θMinus y := fun y ↦
    mul_pos_of_neg_of_neg (hPlus_neg y) (hMinus_neg y)
  have habsH_pos : ∀ y, 0 < absH y := fun y ↦ Real.sqrt_pos.mpr (hprod_pos y)
  have habsH_sq : absH x ^ 2 = θPlus x * θMinus x := Real.sq_sqrt (hprod_pos x).le
  have hprod_md : MDiff (fun y ↦ θPlus y * θMinus y) := hθPlus.mul hθMinus
  have habsH_md : MDiff absH := fun y ↦
    ((Real.hasDerivAt_sqrt (hprod_pos y).ne').differentiableAt.mdifferentiableAt).comp y
      (hprod_md y)
  have hinv_md : MDiff (fun y ↦ 1 / absH y) := by
    have hinv_eq : (fun y ↦ 1 / absH y) = absH⁻¹ := by funext y; simp [one_div]
    rw [hinv_eq]
    exact fun y ↦ (habsH_md y).inv (habsH_pos y).ne'
  have hf1 : MDiff (fun y ↦ -(θMinus y / 2)) := by
    have h : (fun y ↦ -(θMinus y / 2)) = fun y ↦ (-1 / 2 : ℝ) * θMinus y := by funext y; ring
    rw [h]
    exact fun y ↦ mdifferentiableAt_const.mul (hθMinus y)
  have hf2 : MDiff (fun y ↦ θPlus y / 2) := by
    have h : (fun y ↦ θPlus y / 2) = fun y ↦ (1 / 2 : ℝ) * θPlus y := by funext y; ring
    rw [h]
    exact fun y ↦ mdifferentiableAt_const.mul (hθPlus y)
  let J : ∀ y : M, V y := fun y ↦
    nullConjugateCurvatureVec (lPlus y) (lMinus y) (θPlus y) (θMinus y)
  have hJ_md : MDiff (T% J) :=
    mdifferentiable_add_section
      (mdifferentiable_smul_section hf1 hlPlus)
      (mdifferentiable_smul_section hf2 hlMinus)
  have heJ_eq : eJ = (fun y ↦ 1 / absH y) • J := rfl
  have hortho_x : B x (J x) (-nullMeanCurvatureVec (lPlus x) (lMinus x) (θPlus x) (θMinus x)) =
      0 := by
    rw [map_neg, hB_symm,
      nullMeanCurvatureVec_inner_conjugate ⟨fun u w ↦ hB_symm x u w⟩ (hnull x), neg_zero]
  have hcov_eJ : cov eJ x Y =
      (1 / absH x) • cov J x Y + d% (fun y ↦ 1 / absH y) x Y • J x := by
    rw [heJ_eq, cov.covariantDerivative_smul_section_apply (hinv_md x) (hJ_md x) Y]
  have hlhs : normalConnectionOneForm I cov B hB_symm hB_cont eJ eH x Y =
      (1 / (θPlus x * θMinus x)) *
        B x (cov J x Y) (-nullMeanCurvatureVec (lPlus x) (lMinus x) (θPlus x) (θMinus x)) := by
    rw [normalConnectionOneForm_apply, hcov_eJ]
    dsimp only [eH]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hortho_x, mul_zero, add_zero]
    have hsq_inv : 1 / absH x * (1 / absH x) = 1 / (θPlus x * θMinus x) := by
      rw [← habsH_sq]; ring
    linear_combination
      B x (cov J x Y) (-nullMeanCurvatureVec (lPlus x) (lMinus x) (θPlus x) (θMinus x)) * hsq_inv
  have hd_log_absH : mvfderiv I (fun y ↦ Real.log (absH y)) x Y =
      (1 / 2 : ℝ) * (mvfderiv I θPlus x Y / θPlus x + mvfderiv I θMinus x Y / θMinus x) := by
    have hfun : (fun y ↦ Real.log (absH y)) =
        (ContinuousLinearMap.toSpanSingleton ℝ (1 / 2 : ℝ)) ∘
          ((fun y ↦ Real.log (-θPlus y)) + (fun y ↦ Real.log (-θMinus y))) := by
      funext y
      have hpos1 : 0 < -θPlus y := neg_pos.mpr (hPlus_neg y)
      have hpos2 : 0 < -θMinus y := neg_pos.mpr (hMinus_neg y)
      have hmul : θPlus y * θMinus y = (-θPlus y) * (-θMinus y) := by ring
      dsimp only [absH]
      simp only [Function.comp_apply, Pi.add_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      rw [hmul, Real.log_sqrt (mul_pos hpos1 hpos2).le, Real.log_mul hpos1.ne' hpos2.ne']
      ring
    have hd1 : mvfderiv I (fun y ↦ Real.log (-θPlus y)) x Y = mvfderiv I θPlus x Y / θPlus x := by
      have hcomp := TauCeti.mvfderiv_scalar_comp (hθPlus.neg x)
        (Real.hasDerivAt_log (neg_pos.mpr (hPlus_neg x)).ne').differentiableAt
      change mvfderiv I (Real.log ∘ (-θPlus)) x Y = _
      rw [hcomp, smul_apply, Pi.neg_apply,
        (Real.hasDerivAt_log (neg_pos.mpr (hPlus_neg x)).ne').deriv,
        smul_eq_mul, mvfderiv_neg, neg_apply]
      field_simp [(hPlus_neg x).ne]
    have hd2 : mvfderiv I (fun y ↦ Real.log (-θMinus y)) x Y =
        mvfderiv I θMinus x Y / θMinus x := by
      have hcomp := TauCeti.mvfderiv_scalar_comp (hθMinus.neg x)
        (Real.hasDerivAt_log (neg_pos.mpr (hMinus_neg x)).ne').differentiableAt
      change mvfderiv I (Real.log ∘ (-θMinus)) x Y = _
      rw [hcomp, smul_apply, Pi.neg_apply,
        (Real.hasDerivAt_log (neg_pos.mpr (hMinus_neg x)).ne').deriv,
        smul_eq_mul, mvfderiv_neg, neg_apply]
      field_simp [(hMinus_neg x).ne]
    have hmd_l1 : MDiffAt (fun y ↦ Real.log (-θPlus y)) x :=
      ((Real.hasDerivAt_log
        (neg_pos.mpr (hPlus_neg x)).ne').differentiableAt.mdifferentiableAt).comp
        x (hθPlus.neg x)
    have hmd_l2 : MDiffAt (fun y ↦ Real.log (-θMinus y)) x :=
      ((Real.hasDerivAt_log
        (neg_pos.mpr (hMinus_neg x)).ne').differentiableAt.mdifferentiableAt).comp
        x (hθMinus.neg x)
    rw [hfun, ContinuousLinearMap.mvfderiv_comp_apply _ (hmd_l1.add hmd_l2) Y,
      mvfderiv_add hmd_l1 hmd_l2, add_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hd1, hd2]
    ring
  have hd_log_absMinus : mvfderiv I (fun y ↦ Real.log |θMinus y|) x Y =
      mvfderiv I θMinus x Y / θMinus x := by
    have hfun : (fun y ↦ Real.log |θMinus y|) = fun y ↦ Real.log (-θMinus y) := by
      funext y; rw [abs_of_neg (hMinus_neg y)]
    have hcomp := TauCeti.mvfderiv_scalar_comp (hθMinus.neg x)
      (Real.hasDerivAt_log (neg_pos.mpr (hMinus_neg x)).ne').differentiableAt
    rw [hfun]
    change mvfderiv I (Real.log ∘ (-θMinus)) x Y = _
    rw [hcomp, smul_apply, Pi.neg_apply,
      (Real.hasDerivAt_log (neg_pos.mpr (hMinus_neg x)).ne').deriv,
      smul_eq_mul, mvfderiv_neg, neg_apply]
    field_simp [(hMinus_neg x).ne]
  rw [hlhs, cov_nullConj_inner_negMean cov B hB_symm hcov_metric hlPlus hlMinus hnull
    hθPlus hθMinus x Y, hd_log_absH, hd_log_absMinus]
  have hp_ne : θPlus x ≠ 0 := (hPlus_neg x).ne
  have hm_ne : θMinus x ≠ 0 := (hMinus_neg x).ne
  field_simp [hp_ne, hm_ne]
  ring

/-- **Null-frame connection 1-form formula (spacelike regime, `Main.tex:311`).** For an untrapped
surface (`Θ_+ > 0`, `Θ_- < 0`) with `|H| = √(-Θ_+ Θ_-)`, `e_H = -H / |H|`, and `e_J = J / |H|`,
the connection 1-form `α_H(Y) = B(∇_Y e_H, e_J)` satisfies the exact same null-frame expansion
`α_H(Y) = Y(ln |H|) - Y(ln |Θ_-|) - (1 / 2) B(∇_Y l^-, l^+)`. -/
theorem normalConnectionOneForm_nullFrame_spacelike
    (cov : CovariantDerivative I F V)
    (B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ)
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hB_cont : ∀ x u, Continuous (fun w ↦ B x u w))
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {lPlus lMinus : ∀ x : M, V x} (hlPlus : MDiff (T% lPlus)) (hlMinus : MDiff (T% lMinus))
    (hnull : ∀ y, TauCeti.Manifold.IsNullNormalPair (B y) (lPlus y) (lMinus y))
    {θPlus θMinus : M → ℝ} (hθPlus : MDiff θPlus) (hθMinus : MDiff θMinus)
    (hPlus_pos : ∀ y, 0 < θPlus y) (hMinus_neg : ∀ y, θMinus y < 0)
    (x : M) (Y : TangentSpace I x) :
    let absH : M → ℝ := fun y ↦ Real.sqrt (-(θPlus y * θMinus y))
    let eH : ∀ y : M, V y := fun y ↦
      (1 / absH y) • (-nullMeanCurvatureVec (lPlus y) (lMinus y) (θPlus y) (θMinus y))
    let eJ : ∀ y : M, V y := fun y ↦
      (1 / absH y) • nullConjugateCurvatureVec (lPlus y) (lMinus y) (θPlus y) (θMinus y)
    normalConnectionOneForm I cov B hB_symm hB_cont eH eJ x Y =
      mvfderiv I (fun y ↦ Real.log (absH y)) x Y -
        mvfderiv I (fun y ↦ Real.log |θMinus y|) x Y -
        (1 / 2 : ℝ) * B x (cov lMinus x Y) (lPlus x) := by
  intro absH eH eJ
  have hprod_pos : ∀ y, 0 < -(θPlus y * θMinus y) := fun y ↦ by
    nlinarith [hPlus_pos y, hMinus_neg y]
  have habsH_pos : ∀ y, 0 < absH y := fun y ↦ Real.sqrt_pos.mpr (hprod_pos y)
  have habsH_sq : absH x ^ 2 = -(θPlus x * θMinus x) := Real.sq_sqrt (hprod_pos x).le
  have hprod_md : MDiff (fun y ↦ -(θPlus y * θMinus y)) := (hθPlus.mul hθMinus).neg
  have habsH_md : MDiff absH := fun y ↦
    ((Real.hasDerivAt_sqrt (hprod_pos y).ne').differentiableAt.mdifferentiableAt).comp y
      (hprod_md y)
  have hinv_md : MDiff (fun y ↦ 1 / absH y) := by
    have hinv_eq : (fun y ↦ 1 / absH y) = absH⁻¹ := by funext y; simp [one_div]
    rw [hinv_eq]
    exact fun y ↦ (habsH_md y).inv (habsH_pos y).ne'
  have hf1 : MDiff (fun y ↦ -(θMinus y / 2)) := by
    have h : (fun y ↦ -(θMinus y / 2)) = fun y ↦ (-1 / 2 : ℝ) * θMinus y := by funext y; ring
    rw [h]
    exact fun y ↦ mdifferentiableAt_const.mul (hθMinus y)
  have hf1_pos : MDiff (fun y ↦ θMinus y / 2) := by
    have h : (fun y ↦ θMinus y / 2) = fun y ↦ (1 / 2 : ℝ) * θMinus y := by funext y; ring
    rw [h]
    exact fun y ↦ mdifferentiableAt_const.mul (hθMinus y)
  have hf2 : MDiff (fun y ↦ θPlus y / 2) := by
    have h : (fun y ↦ θPlus y / 2) = fun y ↦ (1 / 2 : ℝ) * θPlus y := by funext y; ring
    rw [h]
    exact fun y ↦ mdifferentiableAt_const.mul (hθPlus y)
  let J : ∀ y : M, V y := fun y ↦
    nullConjugateCurvatureVec (lPlus y) (lMinus y) (θPlus y) (θMinus y)
  let negH : ∀ y : M, V y := fun y ↦
    -nullMeanCurvatureVec (lPlus y) (lMinus y) (θPlus y) (θMinus y)
  have hJ_md : MDiff (T% J) :=
    mdifferentiable_add_section
      (mdifferentiable_smul_section hf1 hlPlus)
      (mdifferentiable_smul_section hf2 hlMinus)
  have hnegH_md : MDiff (T% negH) :=
    mdifferentiable_neg_section
      (mdifferentiable_add_section
        (mdifferentiable_smul_section hf1_pos hlPlus)
        (mdifferentiable_smul_section hf2 hlMinus))
  have heJ_eq : eJ = (fun y ↦ 1 / absH y) • J := rfl
  have heH_eq : eH = (fun y ↦ 1 / absH y) • negH := rfl
  have hortho_y : ∀ y, B y (eJ y) (eH y) = 0 := by
    intro y
    dsimp only [eJ, eH]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_neg]
    rw [hB_symm y, nullMeanCurvatureVec_inner_conjugate ⟨fun u w ↦ hB_symm y u w⟩ (hnull y),
      mul_zero, neg_zero, mul_zero]
  have hantisymm : normalConnectionOneForm I cov B hB_symm hB_cont eH eJ x Y =
      -normalConnectionOneForm I cov B hB_symm hB_cont eJ eH x Y := by
    have heH_md : MDiff (T% eH) := mdifferentiable_smul_section hinv_md hnegH_md
    have heJ_md : MDiff (T% eJ) := mdifferentiable_smul_section hinv_md hJ_md
    have hd := hcov_metric eJ eH x (heJ_md x) (heH_md x) Y
    have hconst : (fun y ↦ B y (eJ y) (eH y)) = fun _ ↦ (0 : ℝ) := funext hortho_y
    rw [hconst, mvfderiv_const, zero_apply, hB_symm x (eJ x) (cov eH x Y)] at hd
    simp only [normalConnectionOneForm_apply]
    linarith
  have hortho_x : B x (J x) (negH x) = 0 := by
    dsimp only [J, negH]
    rw [map_neg, hB_symm,
      nullMeanCurvatureVec_inner_conjugate ⟨fun u w ↦ hB_symm x u w⟩ (hnull x), neg_zero]
  have hcov_eJ : cov eJ x Y =
      (1 / absH x) • cov J x Y + d% (fun y ↦ 1 / absH y) x Y • J x := by
    rw [heJ_eq, cov.covariantDerivative_smul_section_apply (hinv_md x) (hJ_md x) Y]
  have hlhs : normalConnectionOneForm I cov B hB_symm hB_cont eH eJ x Y =
      (1 / (θPlus x * θMinus x)) *
        B x (cov J x Y) (-nullMeanCurvatureVec (lPlus x) (lMinus x) (θPlus x) (θMinus x)) := by
    rw [hantisymm, normalConnectionOneForm_apply, hcov_eJ]
    dsimp only [eH]
    dsimp only [negH] at hortho_x
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hortho_x, mul_zero, add_zero]
    have hsq_inv : -(1 / absH x * (1 / absH x)) = 1 / (θPlus x * θMinus x) := by
      rw [div_mul_div_comm, one_mul, ← sq, habsH_sq]
      field_simp [(hPlus_pos x).ne', (hMinus_neg x).ne]
    linear_combination
      B x (cov J x Y) (-nullMeanCurvatureVec (lPlus x) (lMinus x) (θPlus x) (θMinus x)) * hsq_inv
  have hd_log_absH : mvfderiv I (fun y ↦ Real.log (absH y)) x Y =
      (1 / 2 : ℝ) * (mvfderiv I θPlus x Y / θPlus x + mvfderiv I θMinus x Y / θMinus x) := by
    have hfun : (fun y ↦ Real.log (absH y)) =
        (ContinuousLinearMap.toSpanSingleton ℝ (1 / 2 : ℝ)) ∘
          ((fun y ↦ Real.log (θPlus y)) + (fun y ↦ Real.log (-θMinus y))) := by
      funext y
      have hpos1 : 0 < θPlus y := hPlus_pos y
      have hpos2 : 0 < -θMinus y := neg_pos.mpr (hMinus_neg y)
      have hmul : -(θPlus y * θMinus y) = θPlus y * (-θMinus y) := by ring
      dsimp only [absH]
      simp only [Function.comp_apply, Pi.add_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      rw [hmul, Real.log_sqrt (mul_pos hpos1 hpos2).le, Real.log_mul hpos1.ne' hpos2.ne']
      ring
    have hd1 : mvfderiv I (fun y ↦ Real.log (θPlus y)) x Y = mvfderiv I θPlus x Y / θPlus x := by
      have hcomp := TauCeti.mvfderiv_scalar_comp (hθPlus x)
        (Real.hasDerivAt_log (hPlus_pos x).ne').differentiableAt
      change mvfderiv I (Real.log ∘ θPlus) x Y = _
      rw [hcomp, smul_apply,
        (Real.hasDerivAt_log (hPlus_pos x).ne').deriv, smul_eq_mul]
      field_simp [(hPlus_pos x).ne']
    have hd2 : mvfderiv I (fun y ↦ Real.log (-θMinus y)) x Y =
        mvfderiv I θMinus x Y / θMinus x := by
      have hcomp := TauCeti.mvfderiv_scalar_comp (hθMinus.neg x)
        (Real.hasDerivAt_log (neg_pos.mpr (hMinus_neg x)).ne').differentiableAt
      change mvfderiv I (Real.log ∘ (-θMinus)) x Y = _
      rw [hcomp, smul_apply, Pi.neg_apply,
        (Real.hasDerivAt_log (neg_pos.mpr (hMinus_neg x)).ne').deriv,
        smul_eq_mul, mvfderiv_neg, neg_apply]
      field_simp [(hMinus_neg x).ne]
    have hmd_l1 : MDiffAt (fun y ↦ Real.log (θPlus y)) x :=
      ((Real.hasDerivAt_log (hPlus_pos x).ne').differentiableAt.mdifferentiableAt).comp x
        (hθPlus x)
    have hmd_l2 : MDiffAt (fun y ↦ Real.log (-θMinus y)) x :=
      ((Real.hasDerivAt_log
        (neg_pos.mpr (hMinus_neg x)).ne').differentiableAt.mdifferentiableAt).comp
        x (hθMinus.neg x)
    rw [hfun, ContinuousLinearMap.mvfderiv_comp_apply _ (hmd_l1.add hmd_l2) Y,
      mvfderiv_add hmd_l1 hmd_l2, add_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hd1, hd2]
    ring
  have hd_log_absMinus : mvfderiv I (fun y ↦ Real.log |θMinus y|) x Y =
      mvfderiv I θMinus x Y / θMinus x := by
    have hfun : (fun y ↦ Real.log |θMinus y|) = fun y ↦ Real.log (-θMinus y) := by
      funext y; rw [abs_of_neg (hMinus_neg y)]
    have hcomp := TauCeti.mvfderiv_scalar_comp (hθMinus.neg x)
      (Real.hasDerivAt_log (neg_pos.mpr (hMinus_neg x)).ne').differentiableAt
    rw [hfun]
    change mvfderiv I (Real.log ∘ (-θMinus)) x Y = _
    rw [hcomp, smul_apply, Pi.neg_apply,
      (Real.hasDerivAt_log (neg_pos.mpr (hMinus_neg x)).ne').deriv,
      smul_eq_mul, mvfderiv_neg, neg_apply]
    field_simp [(hMinus_neg x).ne]
  rw [hlhs, cov_nullConj_inner_negMean cov B hB_symm hcov_metric hlPlus hlMinus hnull
    hθPlus hθMinus x Y, hd_log_absH, hd_log_absMinus]
  have hp_ne : θPlus x ≠ 0 := (hPlus_pos x).ne'
  have hm_ne : θMinus x ≠ 0 := (hMinus_neg x).ne
  field_simp [hp_ne, hm_ne]
  ring

end CovariantNullConnection

end NullFrameConnection

/-! ### 2. Exact Horizon-Limit Logarithmic Rewrites (`Main.tex:308–317`) -/

section HorizonLogRewrites

/-- The logarithmic variable `y = ln(-Δτ / √(1 - |∇τ|²) + √(|H|² + (Δτ)² / (1 - |∇τ|²)))`
introduced in `Main.tex:313`. -/
def timelikeHorizonLogMinus (absH gradNormSq lap : ℝ) : ℝ :=
  Real.log (-lap / Real.sqrt (1 - gradNormSq) +
    Real.sqrt (absH ^ 2 + lap ^ 2 / (1 - gradNormSq)))

/-- The conjugate logarithmic variable `ỹ = ln(Δτ / √(1 - |∇τ|²) + √(|H|² + (Δτ)² / (1 - |∇τ|²)))`
in which `∇ln|H|` cancels identically against `α_J`. -/
def timelikeHorizonLogPlus (absH gradNormSq lap : ℝ) : ℝ :=
  Real.log (lap / Real.sqrt (1 - gradNormSq) +
    Real.sqrt (absH ^ 2 + lap ^ 2 / (1 - gradNormSq)))

/-- Pointwise identity `y = ln |H| - θ` (`Main.tex:313`) when `0 < |H|` and `|∇τ|² < 1`. -/
theorem timelikeHorizonLogMinus_eq_log_sub_angle {absH gradNormSq lap : ℝ}
    (habsH : 0 < absH) (hgrad : gradNormSq < 1) :
    timelikeHorizonLogMinus absH gradNormSq lap =
      Real.log absH - timelikeGaugeAngle absH gradNormSq lap := by
  have hs_pos : 0 < Real.sqrt (1 - gradNormSq) := Real.sqrt_pos.mpr (sub_pos.mpr hgrad)
  have hs_sq : Real.sqrt (1 - gradNormSq) ^ 2 = 1 - gradNormSq :=
    Real.sq_sqrt (sub_pos.mpr hgrad).le
  set a := lap / Real.sqrt (1 - gradNormSq)
  have hrad : absH ^ 2 + lap ^ 2 / (1 - gradNormSq) = absH ^ 2 + a ^ 2 := by
    dsimp only [a]; rw [div_pow, hs_sq]
  have hpos_plus : 0 < a + Real.sqrt (absH ^ 2 + a ^ 2) := by
    have hlt : |a| < Real.sqrt (absH ^ 2 + a ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith [sq_pos_of_pos habsH])
    linarith [neg_abs_le a]
  have hprod : (-a + Real.sqrt (absH ^ 2 + a ^ 2)) * (a + Real.sqrt (absH ^ 2 + a ^ 2)) =
      absH ^ 2 := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ absH ^ 2 + a ^ 2)
    calc (-a + Real.sqrt (absH ^ 2 + a ^ 2)) * (a + Real.sqrt (absH ^ 2 + a ^ 2))
        = Real.sqrt (absH ^ 2 + a ^ 2) ^ 2 - a ^ 2 := by ring
      _ = absH ^ 2 := by linarith
  have hpos_minus : 0 < -a + Real.sqrt (absH ^ 2 + a ^ 2) := by
    have hpos_rhs : 0 < absH ^ 2 := sq_pos_of_pos habsH
    nlinarith
  have hangle : timelikeGaugeAngle absH gradNormSq lap =
      Real.log ((a + Real.sqrt (absH ^ 2 + a ^ 2)) / absH) := by
    rw [timelikeGaugeAngle_def]
    change Real.log _ = Real.log _
    congr 1
    have hsq_eq : 1 + (lap / (absH * Real.sqrt (1 - gradNormSq))) ^ 2 =
        (absH ^ 2 + a ^ 2) / absH ^ 2 := by
      dsimp only [a]; rw [div_pow, div_pow, hs_sq]
      field_simp [habsH.ne', (sub_pos.mpr hgrad).ne']
      rw [hs_sq]
    rw [hsq_eq, Real.sqrt_div (by positivity), Real.sqrt_sq habsH.le]
    have ha_eq : lap / (absH * Real.sqrt (1 - gradNormSq)) = a / absH := by
      dsimp only [a]; ring
    rw [ha_eq, ← add_div, add_comm]
  have hdiv_eq : -a + Real.sqrt (absH ^ 2 + a ^ 2) =
      absH ^ 2 / (a + Real.sqrt (absH ^ 2 + a ^ 2)) := by
    rw [eq_div_iff hpos_plus.ne', hprod]
  have hneg_a : -lap / Real.sqrt (1 - gradNormSq) = -a := by dsimp only [a]; ring
  rw [timelikeHorizonLogMinus, hneg_a, hrad, hangle,
    Real.log_div hpos_plus.ne' habsH.ne', hdiv_eq,
    Real.log_div (sq_pos_of_pos habsH).ne' hpos_plus.ne', Real.log_pow]
  norm_num
  ring

/-- Pointwise identity `ỹ = ln |H| + θ` when `0 < |H|` and `|∇τ|² < 1`. -/
theorem timelikeHorizonLogPlus_eq_log_add_angle {absH gradNormSq lap : ℝ}
    (habsH : 0 < absH) (hgrad : gradNormSq < 1) :
    timelikeHorizonLogPlus absH gradNormSq lap =
      Real.log absH + timelikeGaugeAngle absH gradNormSq lap := by
  have hs_pos : 0 < Real.sqrt (1 - gradNormSq) := Real.sqrt_pos.mpr (sub_pos.mpr hgrad)
  have hs_sq : Real.sqrt (1 - gradNormSq) ^ 2 = 1 - gradNormSq :=
    Real.sq_sqrt (sub_pos.mpr hgrad).le
  set a := lap / Real.sqrt (1 - gradNormSq)
  have hrad : absH ^ 2 + lap ^ 2 / (1 - gradNormSq) = absH ^ 2 + a ^ 2 := by
    dsimp only [a]; rw [div_pow, hs_sq]
  have hpos_plus : 0 < a + Real.sqrt (absH ^ 2 + a ^ 2) := by
    have hlt : |a| < Real.sqrt (absH ^ 2 + a ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith [sq_pos_of_pos habsH])
    linarith [neg_abs_le a]
  have hangle : timelikeGaugeAngle absH gradNormSq lap =
      Real.log ((a + Real.sqrt (absH ^ 2 + a ^ 2)) / absH) := by
    rw [timelikeGaugeAngle_def]
    change Real.log _ = Real.log _
    congr 1
    have hsq_eq : 1 + (lap / (absH * Real.sqrt (1 - gradNormSq))) ^ 2 =
        (absH ^ 2 + a ^ 2) / absH ^ 2 := by
      dsimp only [a]; rw [div_pow, div_pow, hs_sq]
      field_simp [habsH.ne', (sub_pos.mpr hgrad).ne']
      rw [hs_sq]
    rw [hsq_eq, Real.sqrt_div (by positivity), Real.sqrt_sq habsH.le]
    have ha_eq : lap / (absH * Real.sqrt (1 - gradNormSq)) = a / absH := by
      dsimp only [a]; ring
    rw [ha_eq, ← add_div, add_comm]
  rw [timelikeHorizonLogPlus, hrad, hangle, Real.log_div hpos_plus.ne' habsH.ne']
  ring

section ManifoldHorizonDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma continuous_inner_tangent_ch {V W : (x : M) → TangentSpace I x}
    (hV : Continuous (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    (hW : Continuous (fun x ↦ (⟨x, W x⟩ : TangentBundle I M))) :
    Continuous (fun x ↦ inner ℝ (V x) (W x)) :=
  Continuous.inner_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id) hV hW

private lemma abs_mul_cosh_arsinh_div_hr {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    a * Real.cosh (Real.arsinh (y / (a * b))) = Real.sqrt (a ^ 2 + y ^ 2 / b ^ 2) := by
  calc a * Real.cosh (Real.arsinh (y / (a * b)))
      = Real.sqrt (a ^ 2) * Real.sqrt (1 + (y / (a * b)) ^ 2) := by
          rw [Real.sqrt_sq ha.le, Real.cosh_arsinh]
    _ = Real.sqrt (a ^ 2 * (1 + (y / (a * b)) ^ 2)) :=
          (Real.sqrt_mul (sq_nonneg a) _).symm
    _ = Real.sqrt (a ^ 2 + y ^ 2 / b ^ 2) := by
          congr 1; field_simp [ha.ne', hb.ne']

/-- **Exact horizon-limit decomposition of `8π · QLE^{new}` in `ỹ = θ + ln |H|`.** Substituting
`θ = ỹ - ln |H|` and `α_J = ∇ln|H| - ∇ln|Θ_-| - (1/2) B(∇ l^-, l^+)` cancels `∇ln|H|` identically
and yields the exact integral expansion (`Main.tex:311` corrected). -/
theorem timelikeQLE_horizon_logPlus_decomposition
    (absH0 : M → ℝ) (αH0 : (x : M) → TangentSpace I x)
    (θPlus θMinus τ : M → ℝ)
    (connNull : (x : M) → TangentSpace I x → ℝ)
    (αJ : (x : M) → TangentSpace I x)
    (habsH0 : ContMDiff I 𝓘(ℝ) ∞ absH0) (habsH0_pos : ∀ x, 0 < absH0 x)
    (hαH0 : ContMDiff I I.tangent ∞ (T% αH0))
    (hθPlus : ContMDiff I 𝓘(ℝ) ∞ θPlus) (hθMinus : ContMDiff I 𝓘(ℝ) ∞ θMinus)
    (hPlus_neg : ∀ x, θPlus x < 0) (hMinus_neg : ∀ x, θMinus x < 0)
    (hconn_cont : Continuous (fun x ↦ connNull x (TauCeti.Manifold.mgradient I τ x)))
    (hαJ_eq : ∀ x (Y : TangentSpace I x),
      inner ℝ (αJ x) Y =
        mvfderiv I (fun y ↦ Real.log (Real.sqrt (θPlus y * θMinus y))) x Y -
          mvfderiv I (fun y ↦ Real.log |θMinus y|) x Y -
          (1 / 2 : ℝ) * connNull x Y)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hgrad : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ < 1) :
    let absH : M → ℝ := fun x ↦ Real.sqrt (θPlus x * θMinus x)
    let yTilde : M → ℝ := fun x ↦
      timelikeHorizonLogPlus (absH x) (‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)
        (TauCeti.Manifold.laplaceBeltrami I τ x)
    8 * Real.pi * timelikeQLE I absH0 absH αH0 αJ τ =
      ∫ x, (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
              Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
            referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
            inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
            Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
              absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) -
            mvfderiv I (fun y ↦ Real.log |θMinus y|) x (TauCeti.Manifold.mgradient I τ x) -
            (1 / 2 : ℝ) * connNull x (TauCeti.Manifold.mgradient I τ x) -
            τ x * TauCeti.Manifold.laplaceBeltrami I yTilde x)
        ∂TauCeti.riemannianVolume I M := by
  intro absH yTilde
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let μ := TauCeti.riemannianVolume I M
  have hprod_pos : ∀ x, 0 < θPlus x * θMinus x := fun x ↦
    mul_pos_of_neg_of_neg (hPlus_neg x) (hMinus_neg x)
  have habsH_pos : ∀ x, 0 < absH x := fun x ↦ Real.sqrt_pos.mpr (hprod_pos x)
  have habsH : ContMDiff I 𝓘(ℝ) ∞ absH := fun x ↦
    ((Real.contDiffAt_sqrt (hprod_pos x).ne').contMDiffAt).comp x ((hθPlus.mul hθMinus) x)
  have hsub_pos : ∀ x, 0 < 1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 := fun x ↦ by
    nlinarith [hgrad x, norm_nonneg (TauCeti.Manifold.mgradient I τ x)]
  have hgrad_sq_lt : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 < 1 := fun x ↦ by
    nlinarith [hgrad x, norm_nonneg (TauCeti.Manifold.mgradient I τ x)]
  have hθ₀ := contMDiff_referenceGaugeAngle habsH0 habsH0_pos hτ
  have hθ := contMDiff_timelikeSurfaceAngle habsH habsH_pos hτ hgrad
  have hlogH : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.log (absH x)) := fun x ↦
    ((Real.contDiffAt_log.mpr (habsH_pos x).ne').contMDiffAt).comp x (habsH x)
  have hyTilde_eq : yTilde = fun x ↦ Real.log (absH x) + timelikeSurfaceAngle I absH τ x := by
    funext x
    exact timelikeHorizonLogPlus_eq_log_add_angle (habsH_pos x) (hgrad_sq_lt x)
  have hyTilde : ContMDiff I 𝓘(ℝ) ∞ yTilde := by
    rw [hyTilde_eq]; exact hlogH.add hθ
  have hgrad_τ := contMDiff_mgradient_inf hτ
  have hgrad_y := contMDiff_mgradient_inf hyTilde
  have hΔτ := contMDiff_laplaceBeltrami_inf hτ
  have hΔy := contMDiff_laplaceBeltrami_inf hyTilde
  have hlogM_cont : Continuous (fun x ↦
      mvfderiv I (fun y ↦ Real.log |θMinus y|) x (TauCeti.Manifold.mgradient I τ x)) := by
    have hfun : (fun y ↦ Real.log |θMinus y|) = fun y ↦ Real.log (-θMinus y) := by
      funext y; rw [abs_of_neg (hMinus_neg y)]
    have hsm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.log (-θMinus y)) := fun y ↦
      ((Real.contDiffAt_log.mpr (neg_pos.mpr (hMinus_neg y)).ne').contMDiffAt).comp y
        (hθMinus.neg y)
    have hgr1 : ContMDiff I I.tangent 1
        (T% (TauCeti.Manifold.mgradient I (fun y ↦ Real.log (-θMinus y)))) :=
      (contMDiff_mgradient_inf hsm).of_le (by norm_num)
    have hgr := hgr1.continuous
    have heq : (fun x ↦
        mvfderiv I (fun y ↦ Real.log |θMinus y|) x (TauCeti.Manifold.mgradient I τ x)) =
        fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ Real.log (-θMinus y)) x)
          (TauCeti.Manifold.mgradient I τ x) := by
      funext x; rw [hfun, TauCeti.Manifold.inner_mgradient]
    rw [heq]; exact continuous_inner_tangent_ch hgr hgrad_τ.continuous
  have hpt :
      (fun x ↦ (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
            Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
          referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
          inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x)) -
        (-Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
            Real.cosh (timelikeSurfaceAngle I absH τ x) * absH x -
          inner ℝ (TauCeti.Manifold.mgradient I (timelikeSurfaceAngle I absH τ) x)
            (TauCeti.Manifold.mgradient I τ x) -
          inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τ x))) =
      fun x ↦ (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
            Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
          referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
          inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
          Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
            absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) -
          mvfderiv I (fun y ↦ Real.log |θMinus y|) x (TauCeti.Manifold.mgradient I τ x) -
          (1 / 2 : ℝ) * connNull x (TauCeti.Manifold.mgradient I τ x) -
          τ x * TauCeti.Manifold.laplaceBeltrami I yTilde x) +
        (inner ℝ (TauCeti.Manifold.mgradient I yTilde x) (TauCeti.Manifold.mgradient I τ x) +
          τ x * TauCeti.Manifold.laplaceBeltrami I yTilde x) := by
    funext x
    have hs_pos : 0 < Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
      Real.sqrt_pos.mpr (hsub_pos x)
    have hs_sq : Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) ^ 2 =
        1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 := Real.sq_sqrt (hsub_pos x).le
    have hcosh_eq : Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
          Real.cosh (timelikeSurfaceAngle I absH τ x) * absH x =
        Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
          absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) := by
      have hhyp : Real.cosh (timelikeSurfaceAngle I absH τ x) ^ 2 =
          1 + Real.sinh (timelikeSurfaceAngle I absH τ x) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (timelikeSurfaceAngle I absH τ x)]
      have hsinh : Real.sinh (timelikeSurfaceAngle I absH τ x) =
          TauCeti.Manifold.laplaceBeltrami I τ x /
            (absH x * Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) :=
        Real.sinh_arsinh _
      have hsq_eq : (Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
            Real.cosh (timelikeSurfaceAngle I absH τ x) * absH x) ^ 2 =
          TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
            absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) := by
        calc (Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
              Real.cosh (timelikeSurfaceAngle I absH τ x) * absH x) ^ 2
            = Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) ^ 2 *
                absH x ^ 2 * Real.cosh (timelikeSurfaceAngle I absH τ x) ^ 2 := by ring
          _ = (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) * absH x ^ 2 *
                (1 + (TauCeti.Manifold.laplaceBeltrami I τ x /
                  (absH x * Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2))) ^ 2) := by
              rw [hs_sq, hhyp, hsinh]
          _ = TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
                absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) := by
              have habs_ne : absH x ≠ 0 := (habsH_pos x).ne'
              have hs_ne : Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) ≠ 0 := hs_pos.ne'
              field_simp [habs_ne, hs_ne]
              rw [hs_sq]
              ring
      rw [← hsq_eq, Real.sqrt_sq (by positivity)]
    have hgrad_split : inner ℝ (TauCeti.Manifold.mgradient I yTilde x)
          (TauCeti.Manifold.mgradient I τ x) =
        mvfderiv I (fun y ↦ Real.log (absH y)) x (TauCeti.Manifold.mgradient I τ x) +
          inner ℝ (TauCeti.Manifold.mgradient I (timelikeSurfaceAngle I absH τ) x)
            (TauCeti.Manifold.mgradient I τ x) := by
      have hd1 := (hlogH.of_le (by norm_num)).mdifferentiable one_ne_zero
      have hd2 := (hθ.of_le (by norm_num)).mdifferentiable one_ne_zero
      have hyTilde_eq' : yTilde =
          (fun x ↦ Real.log (absH x)) + timelikeSurfaceAngle I absH τ := hyTilde_eq
      rw [hyTilde_eq', TauCeti.Manifold.mgradient_add (I := I) hd1 hd2, Pi.add_apply,
        inner_add_left, TauCeti.Manifold.inner_mgradient]
    rw [neg_mul, neg_mul, hcosh_eq, hαJ_eq x (TauCeti.Manifold.mgradient I τ x), hgrad_split]
    dsimp only [absH]
    ring
  have hint1 : Integrable (fun x ↦
      Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
        Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
      referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
      inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
      Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
        absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) -
      mvfderiv I (fun y ↦ Real.log |θMinus y|) x (TauCeti.Manifold.mgradient I τ x) -
      (1 / 2 : ℝ) * connNull x (TauCeti.Manifold.mgradient I τ x) -
      τ x * TauCeti.Manifold.laplaceBeltrami I yTilde x) μ := by
    have hc1 : Continuous (fun x ↦
        Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
          Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x) :=
      (((continuous_const.add
        ((Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
          hgrad_τ.continuous).pow 2)).sqrt).mul
        (Real.continuous_cosh.comp hθ₀.continuous)).mul habsH0.continuous
    have hc2 : Continuous (fun x ↦
        referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x) :=
      hθ₀.continuous.mul hΔτ.continuous
    have hc3 : Continuous (fun x ↦ inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x)) :=
      continuous_inner_tangent_ch hαH0.continuous hgrad_τ.continuous
    have hc4 : Continuous (fun x ↦
        Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
          absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2))) :=
      ((hΔτ.continuous.pow 2).add ((habsH.continuous.pow 2).mul (continuous_const.sub
        ((Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
          hgrad_τ.continuous).pow 2)))).sqrt
    have hc7 : Continuous (fun x ↦ τ x * TauCeti.Manifold.laplaceBeltrami I yTilde x) :=
      hτ.continuous.mul hΔy.continuous
    exact ((((((hc1.add hc2).sub hc3).add hc4).sub hlogM_cont).sub
      (continuous_const.mul hconn_cont)).sub hc7).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2_1 : Integrable (fun x ↦
      inner ℝ (TauCeti.Manifold.mgradient I yTilde x) (TauCeti.Manifold.mgradient I τ x)) μ :=
    (continuous_inner_tangent_ch hgrad_y.continuous
      hgrad_τ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2_2 : Integrable (fun x ↦ τ x * TauCeti.Manifold.laplaceBeltrami I yTilde x) μ :=
    (hτ.continuous.mul hΔy.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x ↦
      inner ℝ (TauCeti.Manifold.mgradient I yTilde x) (TauCeti.Manifold.mgradient I τ x) +
        τ x * TauCeti.Manifold.laplaceBeltrami I yTilde x) μ :=
    hint2_1.fun_add hint2_2
  have hint2_zero : ∫ x, (inner ℝ (TauCeti.Manifold.mgradient I yTilde x)
        (TauCeti.Manifold.mgradient I τ x) +
      τ x * TauCeti.Manifold.laplaceBeltrami I yTilde x) ∂μ = 0 := by
    rw [integral_add hint2_1 hint2_2,
      TauCeti.Manifold.integral_mul_laplaceBeltrami (I := I)
        (hτ.of_le (by norm_num)) (HasCompactSupport.of_compactSpace _)
        (hyTilde.of_le (by norm_num))]
    simp_rw [real_inner_comm (TauCeti.Manifold.mgradient I τ _)]
    exact add_neg_cancel _
  rw [timelikeQLE_def, hpt, integral_add hint1 hint2, hint2_zero, add_zero]
  have hpi : (8 * Real.pi) * (1 / (8 * Real.pi)) = 1 := by
    field_simp [Real.pi_ne_zero]
  rw [← mul_assoc, hpi, one_mul]

/-- **Exact horizon-limit decomposition of `8π · QLE^{new}` in `y = ln |H| - θ` (`Main.tex:311`
corrected).** Expressing `θ = ln |H| - y` yields `+ 2 ⟪∇τ, ∇ln|H|⟫ - ⟪∇τ, ∇ln|Θ_-|⟫ -
(1/2) B(∇_{∇τ} l^-, l^+) + τ Δy`. -/
theorem timelikeQLE_horizon_logMinus_decomposition
    (absH0 : M → ℝ) (αH0 : (x : M) → TangentSpace I x)
    (θPlus θMinus τ : M → ℝ)
    (connNull : (x : M) → TangentSpace I x → ℝ)
    (αJ : (x : M) → TangentSpace I x)
    (habsH0 : ContMDiff I 𝓘(ℝ) ∞ absH0) (habsH0_pos : ∀ x, 0 < absH0 x)
    (hαH0 : ContMDiff I I.tangent ∞ (T% αH0))
    (hθPlus : ContMDiff I 𝓘(ℝ) ∞ θPlus) (hθMinus : ContMDiff I 𝓘(ℝ) ∞ θMinus)
    (hPlus_neg : ∀ x, θPlus x < 0) (hMinus_neg : ∀ x, θMinus x < 0)
    (hconn_cont : Continuous (fun x ↦ connNull x (TauCeti.Manifold.mgradient I τ x)))
    (hαJ_eq : ∀ x (Y : TangentSpace I x),
      inner ℝ (αJ x) Y =
        mvfderiv I (fun y ↦ Real.log (Real.sqrt (θPlus y * θMinus y))) x Y -
          mvfderiv I (fun y ↦ Real.log |θMinus y|) x Y -
          (1 / 2 : ℝ) * connNull x Y)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hgrad : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ < 1) :
    let absH : M → ℝ := fun x ↦ Real.sqrt (θPlus x * θMinus x)
    let y : M → ℝ := fun x ↦
      timelikeHorizonLogMinus (absH x) (‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)
        (TauCeti.Manifold.laplaceBeltrami I τ x)
    8 * Real.pi * timelikeQLE I absH0 absH αH0 αJ τ =
      ∫ x, (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
              Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
            referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
            inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
            Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
              absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) +
            2 * mvfderiv I (fun z ↦ Real.log (absH z)) x (TauCeti.Manifold.mgradient I τ x) -
            mvfderiv I (fun z ↦ Real.log |θMinus z|) x (TauCeti.Manifold.mgradient I τ x) -
            (1 / 2 : ℝ) * connNull x (TauCeti.Manifold.mgradient I τ x) +
            τ x * TauCeti.Manifold.laplaceBeltrami I y x)
        ∂TauCeti.riemannianVolume I M := by
  intro absH y
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  let μ := TauCeti.riemannianVolume I M
  have hprod_pos : ∀ x, 0 < θPlus x * θMinus x := fun x ↦
    mul_pos_of_neg_of_neg (hPlus_neg x) (hMinus_neg x)
  have habsH_pos : ∀ x, 0 < absH x := fun x ↦ Real.sqrt_pos.mpr (hprod_pos x)
  have habsH : ContMDiff I 𝓘(ℝ) ∞ absH := fun x ↦
    ((Real.contDiffAt_sqrt (hprod_pos x).ne').contMDiffAt).comp x ((hθPlus.mul hθMinus) x)
  have hgrad_sq_lt : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 < 1 := fun x ↦ by
    nlinarith [hgrad x, norm_nonneg (TauCeti.Manifold.mgradient I τ x)]
  have hθ := contMDiff_timelikeSurfaceAngle habsH habsH_pos hτ hgrad
  have hlogH : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.log (absH x)) := fun x ↦
    ((Real.contDiffAt_log.mpr (habsH_pos x).ne').contMDiffAt).comp x (habsH x)
  let yTilde : M → ℝ := fun x ↦
    timelikeHorizonLogPlus (absH x) (‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)
      (TauCeti.Manifold.laplaceBeltrami I τ x)
  have hy_eq : y = fun x ↦ Real.log (absH x) - timelikeSurfaceAngle I absH τ x := by
    funext x; exact timelikeHorizonLogMinus_eq_log_sub_angle (habsH_pos x) (hgrad_sq_lt x)
  have hyTilde_eq : yTilde = fun x ↦ Real.log (absH x) + timelikeSurfaceAngle I absH τ x := by
    funext x; exact timelikeHorizonLogPlus_eq_log_add_angle (habsH_pos x) (hgrad_sq_lt x)
  have hy : ContMDiff I 𝓘(ℝ) ∞ y := by rw [hy_eq]; exact hlogH.sub hθ
  have hyTilde : ContMDiff I 𝓘(ℝ) ∞ yTilde := by rw [hyTilde_eq]; exact hlogH.add hθ
  have hsum_y : (fun x ↦ y x + yTilde x) = fun x ↦ 2 * Real.log (absH x) := by
    funext x; rw [hy_eq, hyTilde_eq]; ring
  have hΔ_sum : ∀ x, TauCeti.Manifold.laplaceBeltrami I y x +
      TauCeti.Manifold.laplaceBeltrami I yTilde x =
      2 * TauCeti.Manifold.laplaceBeltrami I (fun z ↦ Real.log (absH z)) x := by
    intro x
    have hd1 : ContMDiff I 𝓘(ℝ) 2 y := hy.of_le (by norm_num)
    have hd2 : ContMDiff I 𝓘(ℝ) 2 yTilde := hyTilde.of_le (by norm_num)
    have hlap_add := TauCeti.Manifold.laplaceBeltrami_add (I := I) hd1 hd2 x
    have hlap_smul := TauCeti.Manifold.laplaceBeltrami_smul (I := I) (2 : ℝ)
      (hlogH.of_le (by norm_num)) x
    have hfun_eq : (y + yTilde) = (2 : ℝ) • (fun z ↦ Real.log (absH z)) := by
      funext z; exact congrFun hsum_y z
    rw [← hlap_add, hfun_eq, hlap_smul]
  have hΔlogH := contMDiff_laplaceBeltrami_inf hlogH
  have hgrad_logH := contMDiff_mgradient_inf hlogH
  have hgrad_τ := contMDiff_mgradient_inf hτ
  have hint_a : Integrable (fun x ↦
      inner ℝ (TauCeti.Manifold.mgradient I (fun z ↦ Real.log (absH z)) x)
        (TauCeti.Manifold.mgradient I τ x)) μ :=
    (continuous_inner_tangent_ch hgrad_logH.continuous
      hgrad_τ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_b : Integrable (fun x ↦
      τ x * TauCeti.Manifold.laplaceBeltrami I (fun z ↦ Real.log (absH z)) x) μ :=
    (hτ.continuous.mul hΔlogH.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hibp_logH : ∫ x,
      (mvfderiv I (fun z ↦ Real.log (absH z)) x (TauCeti.Manifold.mgradient I τ x) +
        τ x * TauCeti.Manifold.laplaceBeltrami I (fun z ↦ Real.log (absH z)) x) ∂μ = 0 := by
    have hrew :
        (fun x ↦ mvfderiv I (fun z ↦ Real.log (absH z)) x (TauCeti.Manifold.mgradient I τ x) +
          τ x * TauCeti.Manifold.laplaceBeltrami I (fun z ↦ Real.log (absH z)) x) =
        fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I (fun z ↦ Real.log (absH z)) x)
          (TauCeti.Manifold.mgradient I τ x) +
          τ x * TauCeti.Manifold.laplaceBeltrami I (fun z ↦ Real.log (absH z)) x := by
      funext x; rw [TauCeti.Manifold.inner_mgradient]
    rw [hrew, integral_add hint_a hint_b,
      TauCeti.Manifold.integral_mul_laplaceBeltrami (I := I)
        (hτ.of_le (by norm_num)) (HasCompactSupport.of_compactSpace _) (hlogH.of_le (by norm_num))]
    simp_rw [real_inner_comm (TauCeti.Manifold.mgradient I τ _)]
    exact add_neg_cancel _
  rw [timelikeQLE_horizon_logPlus_decomposition absH0 αH0 θPlus θMinus τ connNull αJ
    habsH0 habsH0_pos hαH0 hθPlus hθMinus hPlus_neg hMinus_neg hconn_cont hαJ_eq hτ hgrad]
  have hdiff_int :
      ∫ x, (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
              Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
            referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
            inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
            Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
              absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) +
            2 * mvfderiv I (fun z ↦ Real.log (absH z)) x (TauCeti.Manifold.mgradient I τ x) -
            mvfderiv I (fun z ↦ Real.log |θMinus z|) x (TauCeti.Manifold.mgradient I τ x) -
            (1 / 2 : ℝ) * connNull x (TauCeti.Manifold.mgradient I τ x) +
            τ x * TauCeti.Manifold.laplaceBeltrami I y x) ∂μ -
      ∫ x, (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
              Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
            referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
            inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
            Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
              absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) -
            mvfderiv I (fun z ↦ Real.log |θMinus z|) x (TauCeti.Manifold.mgradient I τ x) -
            (1 / 2 : ℝ) * connNull x (TauCeti.Manifold.mgradient I τ x) -
            τ x * TauCeti.Manifold.laplaceBeltrami I yTilde x) ∂μ = 0 := by
    have hsub_pt : ∀ x,
        (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
              Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
            referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
            inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
            Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
              absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) +
            2 * mvfderiv I (fun z ↦ Real.log (absH z)) x (TauCeti.Manifold.mgradient I τ x) -
            mvfderiv I (fun z ↦ Real.log |θMinus z|) x (TauCeti.Manifold.mgradient I τ x) -
            (1 / 2 : ℝ) * connNull x (TauCeti.Manifold.mgradient I τ x) +
            τ x * TauCeti.Manifold.laplaceBeltrami I y x) -
        (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
              Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
            referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
            inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
            Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
              absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) -
            mvfderiv I (fun z ↦ Real.log |θMinus z|) x (TauCeti.Manifold.mgradient I τ x) -
            (1 / 2 : ℝ) * connNull x (TauCeti.Manifold.mgradient I τ x) -
            τ x * TauCeti.Manifold.laplaceBeltrami I yTilde x) =
        2 * (mvfderiv I (fun z ↦ Real.log (absH z)) x (TauCeti.Manifold.mgradient I τ x) +
          τ x * TauCeti.Manifold.laplaceBeltrami I (fun z ↦ Real.log (absH z)) x) := by
      intro x
      have hΔs := hΔ_sum x
      linear_combination τ x * hΔs
    have hΔy_cont := (contMDiff_laplaceBeltrami_inf hy).continuous
    have hΔyT_cont := (contMDiff_laplaceBeltrami_inf hyTilde).continuous
    have hc_logH_grad : Continuous (fun x ↦
        mvfderiv I (fun z ↦ Real.log (absH z)) x (TauCeti.Manifold.mgradient I τ x)) := by
      have heq : (fun x ↦ mvfderiv I (fun z ↦ Real.log (absH z)) x
            (TauCeti.Manifold.mgradient I τ x)) =
          fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I (fun z ↦ Real.log (absH z)) x)
            (TauCeti.Manifold.mgradient I τ x) := by
        funext x; rw [TauCeti.Manifold.inner_mgradient]
      rw [heq]; exact continuous_inner_tangent_ch hgrad_logH.continuous hgrad_τ.continuous
    have hlogM_cont : Continuous (fun x ↦
        mvfderiv I (fun z ↦ Real.log |θMinus z|) x (TauCeti.Manifold.mgradient I τ x)) := by
      have hfun : (fun z ↦ Real.log |θMinus z|) = fun z ↦ Real.log (-θMinus z) := by
        funext z; rw [abs_of_neg (hMinus_neg z)]
      have hsm : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ Real.log (-θMinus z)) := fun z ↦
        ((Real.contDiffAt_log.mpr (neg_pos.mpr (hMinus_neg z)).ne').contMDiffAt).comp z
          (hθMinus.neg z)
      have hgr1 : ContMDiff I I.tangent 1
          (T% (TauCeti.Manifold.mgradient I (fun y ↦ Real.log (-θMinus y)))) :=
        (contMDiff_mgradient_inf hsm).of_le (by norm_num)
      have hgr := hgr1.continuous
      have heq : (fun x ↦
          mvfderiv I (fun z ↦ Real.log |θMinus z|) x (TauCeti.Manifold.mgradient I τ x)) =
          fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I (fun z ↦ Real.log (-θMinus z)) x)
            (TauCeti.Manifold.mgradient I τ x) := by
        funext x; rw [hfun, TauCeti.Manifold.inner_mgradient]
      rw [heq]; exact continuous_inner_tangent_ch hgr hgrad_τ.continuous
    have hc_common : Continuous (fun x ↦
        Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
          Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
        referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
        inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
        Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
          absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2))) := by
      have hθ₀ := contMDiff_referenceGaugeAngle habsH0 habsH0_pos hτ
      have hΔτ := (contMDiff_laplaceBeltrami_inf hτ).continuous
      have hgn := (Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x)
        (b := id) hgrad_τ.continuous).pow 2
      exact ((((continuous_const.add hgn).sqrt.mul (Real.continuous_cosh.comp hθ₀.continuous)).mul
        habsH0.continuous).add (hθ₀.continuous.mul hΔτ)).sub
        (continuous_inner_tangent_ch hαH0.continuous hgrad_τ.continuous) |>.add
        ((hΔτ.pow 2).add ((habsH.continuous.pow 2).mul (continuous_const.sub hgn))).sqrt
    have hi1 : Integrable (fun x ↦
        Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
            Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
          referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
          inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
          Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
            absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) +
          2 * mvfderiv I (fun z ↦ Real.log (absH z)) x (TauCeti.Manifold.mgradient I τ x) -
          mvfderiv I (fun z ↦ Real.log |θMinus z|) x (TauCeti.Manifold.mgradient I τ x) -
          (1 / 2) * connNull x (TauCeti.Manifold.mgradient I τ x) +
          τ x * TauCeti.Manifold.laplaceBeltrami I y x) μ :=
      (((((hc_common.add (continuous_const.mul hc_logH_grad)).sub hlogM_cont).sub
        (continuous_const.mul hconn_cont)).add (hτ.continuous.mul hΔy_cont)))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x ↦
        Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
            Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
          referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
          inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
          Real.sqrt (TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 +
            absH x ^ 2 * (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) -
          mvfderiv I (fun z ↦ Real.log |θMinus z|) x (TauCeti.Manifold.mgradient I τ x) -
          (1 / 2) * connNull x (TauCeti.Manifold.mgradient I τ x) -
          τ x * TauCeti.Manifold.laplaceBeltrami I yTilde x) μ :=
      (((hc_common.sub hlogM_cont).sub (continuous_const.mul hconn_cont)).sub
        (hτ.continuous.mul hΔyT_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi1 hi2]
    simp_rw [hsub_pt, integral_const_mul, hibp_logH, mul_zero]
  linarith

omit [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Exact optimal embedding equation in terms of `Δy` (`Main.tex:316` corrected).** With
`y = ln |H| - θ`, `div j^{new} = 0` is equivalent to
`Δy = div(ρ̃₁ ∇τ - α_{H₀} - ∇θ₀ + ∇ln|H| + α_J)`. -/
theorem timelikeOEE_horizon_logMinus_iff
    (absH0 absH : M → ℝ) (αH0 αJ : (x : M) → TangentSpace I x) (τ : M → ℝ)
    (habsH0 : ContMDiff I 𝓘(ℝ) ∞ absH0) (habsH0_pos : ∀ x, 0 < absH0 x)
    (habsH : ContMDiff I 𝓘(ℝ) ∞ absH) (habsH_pos : ∀ x, 0 < absH x)
    (hαH0 : ContMDiff I I.tangent ∞ (T% αH0)) (hαJ : ContMDiff I I.tangent ∞ (T% αJ))
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hgrad : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ < 1) (x : M) :
    let y : M → ℝ := fun z ↦
      timelikeHorizonLogMinus (absH z) (‖TauCeti.Manifold.mgradient I τ z‖ ^ 2)
        (TauCeti.Manifold.laplaceBeltrami I τ z)
    TauCeti.Manifold.divergence I (timelikeCurrent I absH0 absH αH0 αJ τ) x = 0 ↔
      TauCeti.Manifold.laplaceBeltrami I y x =
        TauCeti.Manifold.divergence I
          (fun z ↦ tildeRho1 I absH0 absH τ z • TauCeti.Manifold.mgradient I τ z -
            αH0 z - TauCeti.Manifold.mgradient I (referenceGaugeAngle I absH0 τ) z +
            TauCeti.Manifold.mgradient I (fun w ↦ Real.log (absH w)) z + αJ z) x := by
  intro y
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by decide)
  have hθ₀ := contMDiff_referenceGaugeAngle habsH0 habsH0_pos hτ
  have hθ := contMDiff_timelikeSurfaceAngle habsH habsH_pos hτ hgrad
  have hlogH : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ Real.log (absH z)) := fun z ↦
    ((Real.contDiffAt_log.mpr (habsH_pos z).ne').contMDiffAt).comp z (habsH z)
  have hgrad_sq_lt : ∀ z, ‖TauCeti.Manifold.mgradient I τ z‖ ^ 2 < 1 := fun z ↦ by
    nlinarith [hgrad z, norm_nonneg (TauCeti.Manifold.mgradient I τ z)]
  have hy_eq : y = fun z ↦ Real.log (absH z) - timelikeSurfaceAngle I absH τ z := by
    funext z; exact timelikeHorizonLogMinus_eq_log_sub_angle (habsH_pos z) (hgrad_sq_lt z)
  have hy : ContMDiff I 𝓘(ℝ) ∞ y := by rw [hy_eq]; exact hlogH.sub hθ
  have hgrad_y : ∀ z, TauCeti.Manifold.mgradient I y z =
      TauCeti.Manifold.mgradient I (fun w ↦ Real.log (absH w)) z -
        TauCeti.Manifold.mgradient I (timelikeSurfaceAngle I absH τ) z := by
    intro z
    have hd1 := (hlogH.of_le (by norm_num)).mdifferentiable one_ne_zero
    have hd2 := (hθ.of_le (by norm_num)).mdifferentiable one_ne_zero
    have hsub : (fun w ↦ Real.log (absH w) - timelikeSurfaceAngle I absH τ w) =
        (fun w ↦ Real.log (absH w)) + (-timelikeSurfaceAngle I absH τ) := rfl
    rw [hy_eq, hsub, TauCeti.Manifold.mgradient_add (I := I) hd1 hd2.neg]
    simp only [TauCeti.Manifold.mgradient_neg, Pi.add_apply, sub_eq_add_neg]
  have hgrad_dθ : ∀ z, TauCeti.Manifold.mgradient I
        (fun w ↦ referenceGaugeAngle I absH0 τ w - timelikeSurfaceAngle I absH τ w) z =
      TauCeti.Manifold.mgradient I (referenceGaugeAngle I absH0 τ) z -
        TauCeti.Manifold.mgradient I (timelikeSurfaceAngle I absH τ) z := by
    intro z
    have hd1 := (hθ₀.of_le (by norm_num)).mdifferentiable one_ne_zero
    have hd2 := (hθ.of_le (by norm_num)).mdifferentiable one_ne_zero
    have hsub : (fun w ↦ referenceGaugeAngle I absH0 τ w - timelikeSurfaceAngle I absH τ w) =
        referenceGaugeAngle I absH0 τ + (-timelikeSurfaceAngle I absH τ) := rfl
    rw [hsub, TauCeti.Manifold.mgradient_add (I := I) hd1 hd2.neg]
    simp only [TauCeti.Manifold.mgradient_neg, Pi.add_apply, sub_eq_add_neg]
  let rhsVec : (z : M) → TangentSpace I z := fun z ↦
    tildeRho1 I absH0 absH τ z • TauCeti.Manifold.mgradient I τ z -
      αH0 z - TauCeti.Manifold.mgradient I (referenceGaugeAngle I absH0 τ) z +
      TauCeti.Manifold.mgradient I (fun w ↦ Real.log (absH w)) z + αJ z
  have hvec_rel : rhsVec = timelikeCurrent I absH0 absH αH0 αJ τ +
      TauCeti.Manifold.mgradient I y := by
    funext z
    simp only [rhsVec]
    have hcosh₀ : absH0 z * Real.cosh (referenceGaugeAngle I absH0 τ z) =
        Real.sqrt (absH0 z ^ 2 + TauCeti.Manifold.laplaceBeltrami I τ z ^ 2 /
          (1 + ‖TauCeti.Manifold.mgradient I τ z‖ ^ 2)) := by
      have hb : 0 < Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ z‖ ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      rw [referenceGaugeAngle_def, abs_mul_cosh_arsinh_div_hr (habsH0_pos z) hb, neg_sq,
        Real.sq_sqrt (by positivity)]
    have hcosh : absH z * Real.cosh (timelikeSurfaceAngle I absH τ z) =
        Real.sqrt (absH z ^ 2 + TauCeti.Manifold.laplaceBeltrami I τ z ^ 2 /
          (1 - ‖TauCeti.Manifold.mgradient I τ z‖ ^ 2)) := by
      have hsub : 0 < 1 - ‖TauCeti.Manifold.mgradient I τ z‖ ^ 2 := by
        nlinarith [hgrad z, norm_nonneg (TauCeti.Manifold.mgradient I τ z)]
      have hb : 0 < Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ z‖ ^ 2) :=
        Real.sqrt_pos.mpr hsub
      rw [timelikeSurfaceAngle_def, timelikeGaugeAngle_def,
        abs_mul_cosh_arsinh_div_hr (habsH_pos z) hb, Real.sq_sqrt hsub.le]
    rw [Pi.add_apply, timelikeCurrent_def, tildeRho1_def, hcosh₀, hcosh,
      hgrad_y z, hgrad_dθ z, sub_smul]
    abel
  have hj_md : MDifferentiableAt I I.tangent
      (T% (timelikeCurrent I absH0 absH αH0 αJ τ)) x :=
    ((contMDiff_timelikeCurrent habsH0 habsH0_pos habsH habsH_pos hαH0 hαJ hτ hgrad).of_le
      (by norm_num)).mdifferentiable one_ne_zero x
  have hgy_md : MDifferentiableAt I I.tangent
      (T% (TauCeti.Manifold.mgradient I y)) x :=
    TauCeti.Manifold.mdifferentiable_mgradient (I := I) (hy.of_le (by norm_num)) x
  change TauCeti.Manifold.divergence I (timelikeCurrent I absH0 absH αH0 αJ τ) x = 0 ↔
    TauCeti.Manifold.laplaceBeltrami I y x = TauCeti.Manifold.divergence I rhsVec x
  rw [TauCeti.Manifold.laplaceBeltrami_def, hvec_rel,
    TauCeti.Manifold.divergence_add I _ _ x hj_md hgy_md]
  constructor
  · intro h0; rw [h0, zero_add]
  · intro heq; linarith

end ManifoldHorizonDecomposition

end HorizonLogRewrites

end Papers.arxiv_2407_00593
end
