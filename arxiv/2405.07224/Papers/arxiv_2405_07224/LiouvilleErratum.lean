module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Flow
public import Papers.arxiv_2405_07224.RiemannianLiouville
public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Induced

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_07224.Dynamics


/-!
# Counterexample to Literal Equation `eq:liouville-riemannian` (`App-Geometry.tex:254-256`)

This module constructs an explicit $1$-dimensional counterexample showing that the literal
coordinate integral $\int_{\chi(U_t)} \mathrm{div}_g(X)\,dx$ in `eq:liouville-riemannian`
(`App-Geometry.tex:254-256`) differs from $\frac{d}{dt} \mathrm{vol}_g(U_t)$ when the metric
density factor $\sqrt{\det G}$ is omitted:

- Manifold: $\mathbb{R}$ (`realUnivOpens := ⊤`) equipped with the constant Riemannian metric
  $g = 4\,dx^2$ (`metricFourOnReal`, induced by $x \mapsto 2x$).
- Vector field & flow: $X(x) = x \frac{\partial}{\partial x}$ with smooth global flow
  $\Phi_t(x) = e^t x$ (`erratumFlow`).
- Open bounded domain: $S = (0, 1)$ (`erratumOpenSet`), contained in the compact interval $[0, 1]$
  and in the global chart `(chartAt ℝ α)` (`extChartAt = id`).
- Result (`eq_liouville_riemannian_counterexample`): at $t_0 = 0$,
  $\frac{d}{dt}\big|_{t=0} \mathrm{vol}_g(\Phi_t(S)) = 2$ (agreeing with the repaired formula
  `riemannianLiouville_withMetric` in `RiemannianLiouville.lean`), whereas the literal RHS
  $\int_{\chi(\Phi_0(S))} \mathrm{div}_g(X)(\chi^{-1}(y))\,dy = \int_0^1 1\,dy = 1 \ne 2$.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open MeasureTheory Set
open scoped ContDiff Manifold Matrix Topology

section LiouvilleCounterexample

/-- Whole real line viewed as an open submanifold `TopologicalSpace.Opens ℝ`. -/
def realUnivOpens : TopologicalSpace.Opens ℝ := ⊤

theorem contMDiff_two_mul_opens :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⊤ + 1 : ℕ∞ω) (fun y : realUnivOpens ↦ (2 : ℝ) * y.1) := by
  have htop : (⊤ + 1 : ℕ∞ω) = ⊤ := by simp
  rw [htop]
  have hcd : ContDiff ℝ ⊤ (fun x : ℝ ↦ (2 : ℝ) * x) := contDiff_const.mul contDiff_id
  exact hcd.contMDiff.comp contMDiff_subtype_val

private theorem mvfderiv_two_mul_apply (y : realUnivOpens)
    (v : TangentSpace 𝓘(ℝ, ℝ) y) :
    mvfderiv 𝓘(ℝ, ℝ) (fun w : realUnivOpens ↦ (2 : ℝ) * w.1) y v =
      (2 : ℝ) *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (y : ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv y v) := by
  have hfd : HasFDerivAt (fun x : ℝ ↦ (2 : ℝ) * x) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) y.1 :=
    (hasFDerivAt_id (y : ℝ)).const_mul (2 : ℝ)
  have hraw : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ ↦ (2 : ℝ) * x) y.1 :=
    hfd.differentiableAt.mdifferentiableAt
  have hsub : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : realUnivOpens → ℝ) y :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero y
  have hcomp : (fun w : realUnivOpens ↦ (2 : ℝ) * w.1) = (fun x : ℝ ↦ (2 : ℝ) * x) ∘ Subtype.val :=
    rfl
  rw [mvfderiv_apply_eq_mfderiv_apply, hcomp, mfderiv_comp_apply y hraw hsub v,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply, hfd.fderiv]
  rfl

theorem injective_mvfderiv_two_mul (y : realUnivOpens) :
    Function.Injective (mvfderiv 𝓘(ℝ, ℝ) (fun w : realUnivOpens ↦ (2 : ℝ) * w.1) y) := by
  intro v w hvw
  rw [mvfderiv_two_mul_apply, mvfderiv_two_mul_apply] at hvw
  have hvw' := mul_left_cancel₀ (two_ne_zero' ℝ) hvw
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv y).injective
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (y : ℝ)).injective hvw')

/-- Smooth Riemannian metric $4\,dx^2$ on $\mathbb{R}$ (`realUnivOpens := ⊤`), induced by
the global immersion $x \mapsto 2x$. -/
noncomputable def metricFourOnReal :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ⊤ ℝ
      (fun x : realUnivOpens ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
  TauCeti.inducedRiemannianMetric (fun y : realUnivOpens ↦ (2 : ℝ) * y.1)
    contMDiff_two_mul_opens injective_mvfderiv_two_mul

theorem metricFourOnReal_inner (y : realUnivOpens) (v w : TangentSpace 𝓘(ℝ, ℝ) y) :
    metricFourOnReal.inner y v w =
      4 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (y : ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv y v) *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (y : ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv y w) := by
  rw [metricFourOnReal, TauCeti.inducedRiemannianMetric_inner, mvfderiv_two_mul_apply,
    mvfderiv_two_mul_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
  simp only [RCLike.re_to_real]
  ring

private def metricFourMatrix : ℝ → Matrix Unit Unit ℝ :=
  fun _ ↦ Matrix.of fun _ _ ↦ (4 : ℝ)

private lemma metricFourOnReal_basis_repr (y : realUnivOpens)
    (v w : TangentSpace 𝓘(ℝ, ℝ) y) :
    metricFourOnReal.inner y v w =
      ∑ p : Unit, ∑ q : Unit,
        metricFourMatrix y.1 p q *
          (Module.Basis.singleton Unit ℝ).repr v p *
          (Module.Basis.singleton Unit ℝ).repr w q := by
  rw [metricFourOnReal_inner, NormedSpace.fromTangentSpace_apply,
    NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  simp only [Fintype.sum_unique, metricFourMatrix, Matrix.of_apply]
  have hv : (Module.Basis.singleton Unit ℝ).repr v default = v :=
    Module.Basis.singleton_repr Unit ℝ v default
  have hw : (Module.Basis.singleton Unit ℝ).repr w default = w :=
    Module.Basis.singleton_repr Unit ℝ w default
  rw [hv, hw]

/-- Radial coordinate vector field $X(x) = x$ on $\mathbb{R}$. -/
def erratumFieldRaw : ℝ → ℝ := id

/-- Global smooth flow $\Phi_t(x) = e^t x$ of $X(x) = x$ on
`TauCeti.WithMetric metricFourOnReal`. -/
noncomputable def erratumFlow : Flow ℝ (TauCeti.WithMetric metricFourOnReal) where
  toFun t z :=
    TauCeti.WithMetric.toWithMetric metricFourOnReal ⟨Real.exp t * z.ofWithMetric.1, trivial⟩
  cont' := by
    refine TauCeti.WithMetric.continuous_toWithMetric.comp ?_
    exact ((Real.continuous_exp.comp continuous_fst).mul
      (continuous_subtype_val.comp
        (TauCeti.WithMetric.continuous_ofWithMetric.comp continuous_snd))).subtype_mk _
  map_add' z t₁ t₂ := by
    apply TauCeti.WithMetric.ofWithMetric_injective
    apply Subtype.ext
    simp only [Real.exp_add]
    ring
  map_zero' z := by
    apply TauCeti.WithMetric.ofWithMetric_injective
    apply Subtype.ext
    simp

@[simp]
theorem erratumFlow_ofWithMetric (t : ℝ) (z : TauCeti.WithMetric metricFourOnReal) :
    (erratumFlow t z).ofWithMetric.1 = Real.exp t * z.ofWithMetric.1 :=
  rfl

theorem contMDiff_erratumFlow :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 (Function.uncurry erratumFlow) := by
  have hraw : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ⊤
      (fun p : ℝ × TauCeti.WithMetric metricFourOnReal ↦ Real.exp p.1 * p.2.ofWithMetric.1) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ⊤
        (fun p : ℝ × TauCeti.WithMetric metricFourOnReal ↦ Real.exp p.1) :=
      Real.contDiff_exp.contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ⊤
        (fun p : ℝ × TauCeti.WithMetric metricFourOnReal ↦ p.2.ofWithMetric.1) :=
      contMDiff_subtype_val.comp
        ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := metricFourOnReal) (k := ⊤)).comp
          contMDiff_snd)
    exact h1.mul h2
  have hcont : Continuous (fun p : ℝ × TauCeti.WithMetric metricFourOnReal ↦
      (⟨Real.exp p.1 * p.2.ofWithMetric.1, trivial⟩ : realUnivOpens)) :=
    ((Real.continuous_exp.comp continuous_fst).mul
      (continuous_subtype_val.comp
        (TauCeti.WithMetric.continuous_ofWithMetric.comp continuous_snd))).subtype_mk
      (fun _ ↦ trivial)
  have hsub : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ⊤
      (fun p : ℝ × TauCeti.WithMetric metricFourOnReal ↦
        (⟨Real.exp p.1 * p.2.ofWithMetric.1, trivial⟩ : realUnivOpens)) :=
    fun p ↦ ⟨hcont.continuousWithinAt, (hraw p).2⟩
  have hto : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ⊤ (Function.uncurry erratumFlow) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := metricFourOnReal) (k := ⊤)).comp hsub
  exact hto.of_le le_top

theorem isMIntegralCurve_erratumFlow (z : TauCeti.WithMetric metricFourOnReal) :
    IsMIntegralCurve (fun t ↦ erratumFlow t z)
      (liftWithMetricField metricFourOnReal erratumFieldRaw) := by
  have heq : (fun t ↦ erratumFlow t z) = fun t ↦
      TauCeti.WithMetric.toWithMetric metricFourOnReal
        ⟨Real.exp t * z.ofWithMetric.1, trivial⟩ := rfl
  rw [heq]
  refine isMIntegralCurve_liftWithMetricField_of_hasDerivAt metricFourOnReal (fun _ ↦ trivial) ?_
  intro t
  simpa [erratumFieldRaw] using (Real.hasDerivAt_exp t).mul_const z.ofWithMetric.1

/-- On $(\mathbb{R}, 4\,dx^2)$, the Riemannian divergence of $X(x) = x$ is identically $1$. -/
theorem tauCeti_divergence_erratumField (z : TauCeti.WithMetric metricFourOnReal) :
    TauCeti.Manifold.divergence 𝓘(ℝ, ℝ)
      (liftWithMetricField metricFourOnReal erratumFieldRaw) z = 1 := by
  let e : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  have hG_cd : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ metricFourMatrix y μ ν) realUnivOpens :=
    fun _ _ ↦ contDiffOn_const
  have hG_pos : ∀ y ∈ realUnivOpens, 0 < (metricFourMatrix y).det := fun y _ ↦ by
    rw [Matrix.det_unique]; simp [metricFourMatrix]
  change TauCeti.Manifold.divergence 𝓘(ℝ, ℝ)
      (liftWithMetricField metricFourOnReal id) z = 1
  rw [tauCeti_divergence_eq_coordDivBasis e metricFourOnReal_basis_repr hG_cd hG_pos
    contDiff_id.contDiffOn z, coordDivBasis_def]
  have hdet (y : ℝ) : (metricFourMatrix y).det = 4 := by
    rw [Matrix.det_unique]; rfl
  simp only [hdet, show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)], Fintype.sum_unique, e, Module.Basis.singleton_repr,
    Module.Basis.singleton_apply, id_eq]
  have hfd : HasFDerivAt (fun y : ℝ ↦ (2 : ℝ) * y) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      z.ofWithMetric.1 := (hasFDerivAt_id z.ofWithMetric.1).const_mul (2 : ℝ)
  rw [hfd.fderiv]
  norm_num

/-- Open bounded interval $(0, 1) \subseteq \mathrm{WithMetric}(\mathrm{metricFourOnReal})$. -/
def erratumOpenSet : Set (TauCeti.WithMetric metricFourOnReal) :=
  {z | z.ofWithMetric.1 ∈ Set.Ioo (0 : ℝ) 1}

theorem isOpen_erratumOpenSet : IsOpen erratumOpenSet :=
  isOpen_Ioo.preimage
    (continuous_subtype_val.comp TauCeti.WithMetric.continuous_ofWithMetric)

theorem subset_compact_erratumOpenSet :
    ∃ K : Set (TauCeti.WithMetric metricFourOnReal), IsCompact K ∧ erratumOpenSet ⊆ K := by
  let φ : ℝ → TauCeti.WithMetric metricFourOnReal :=
    fun x ↦ TauCeti.WithMetric.toWithMetric metricFourOnReal ⟨x, trivial⟩
  have hφ_cont : Continuous φ :=
    TauCeti.WithMetric.continuous_toWithMetric.comp (continuous_id.subtype_mk _)
  refine ⟨φ '' Set.Icc 0 1, isCompact_Icc.image hφ_cont, ?_⟩
  intro z hz
  refine ⟨z.ofWithMetric.1, Ioo_subset_Icc_self hz, ?_⟩
  apply TauCeti.WithMetric.ofWithMetric_injective
  rfl

private theorem image_erratumFlow_eq (t : ℝ) :
    (fun z : TauCeti.WithMetric metricFourOnReal ↦
        (Module.Basis.singleton Unit ℝ).equivFun z.ofWithMetric.1) ''
      (erratumFlow t '' erratumOpenSet) =
      (MeasurableEquiv.funUnique Unit ℝ) ⁻¹' Set.Ioo 0 (Real.exp t) := by
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply]
    change (Module.Basis.singleton Unit ℝ).equivFun (Real.exp t * z.ofWithMetric.1) () ∈
      Set.Ioo 0 (Real.exp t)
    rw [Module.Basis.equivFun_apply, Module.Basis.singleton_repr]
    exact ⟨mul_pos (Real.exp_pos t) hz.1,
      by simpa using mul_lt_mul_of_pos_left hz.2 (Real.exp_pos t)⟩
  · intro hy
    simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply] at hy
    have hxt : Real.exp (-t) * y () ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : 0 < Real.exp (-t) * y () := mul_pos (Real.exp_pos (-t)) hy.1
      have h2 : Real.exp (-t) * y () < 1 := by
        calc Real.exp (-t) * y () < Real.exp (-t) * Real.exp t :=
              mul_lt_mul_of_pos_left hy.2 (Real.exp_pos (-t))
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact ⟨h1, h2⟩
    let x := Real.exp (-t) * y ()
    let z : TauCeti.WithMetric metricFourOnReal :=
      TauCeti.WithMetric.toWithMetric metricFourOnReal ⟨x, trivial⟩
    refine ⟨erratumFlow t z, ⟨z, hxt, rfl⟩, ?_⟩
    ext _
    change (Module.Basis.singleton Unit ℝ).repr (Real.exp t * x) () = y ()
    rw [Module.Basis.singleton_repr]
    dsimp only [x]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Exact Riemannian volume of $\Phi_t((0, 1))$ under $4\,dx^2$:
$\mathrm{vol}_g(\Phi_t((0, 1))) = 2 e^t$. -/
theorem erratum_riemannianVolume_erratumFlow (t : ℝ) :
    (TauCeti.riemannianVolume 𝓘(ℝ, ℝ) (TauCeti.WithMetric metricFourOnReal)
      (erratumFlow t '' erratumOpenSet)).toReal = 2 * Real.exp t := by
  let e : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  have hs : MeasurableSet (erratumFlow t '' erratumOpenSet) :=
    ((erratumFlow.toHomeomorph t).measurableEmbedding).measurableSet_image.mpr
      isOpen_erratumOpenSet.measurableSet
  rw [riemannianVolume_withMetric_eq_lintegral_equivFun e metricFourOnReal_basis_repr hs,
    image_erratumFlow_eq t]
  have hcongr :
      (∫⁻ y in MeasurableEquiv.funUnique Unit ℝ ⁻¹' Set.Ioo 0 (Real.exp t),
        ENNReal.ofReal (Real.sqrt (metricFourMatrix (e.equivFun.symm y)).det) ∂volume) =
      ∫⁻ _ in MeasurableEquiv.funUnique Unit ℝ ⁻¹' Set.Ioo 0 (Real.exp t),
        ENNReal.ofReal 2 ∂volume := by
    refine setLIntegral_congr_fun
      (measurableSet_Ioo.preimage (MeasurableEquiv.funUnique Unit ℝ).measurable) fun y _ ↦ ?_
    have hdet : (metricFourMatrix (e.equivFun.symm y)).det = 4 := by
      rw [Matrix.det_unique]; rfl
    rw [hdet, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcongr, setLIntegral_const,
    (volume_preserving_funUnique Unit ℝ).measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]

/-- At $t_0 = 0$, $\frac{d}{dt}\big|_{t=0} \mathrm{vol}_g(\Phi_t(S)) = 2$. -/
theorem erratum_lhs_hasDerivAt :
    HasDerivAt (fun t ↦ (TauCeti.riemannianVolume 𝓘(ℝ, ℝ) (TauCeti.WithMetric metricFourOnReal)
      (erratumFlow t '' erratumOpenSet)).toReal) 2 0 := by
  have heq : (fun t ↦ (TauCeti.riemannianVolume 𝓘(ℝ, ℝ) (TauCeti.WithMetric metricFourOnReal)
      (erratumFlow t '' erratumOpenSet)).toReal) = fun t ↦ 2 * Real.exp t :=
    funext erratum_riemannianVolume_erratumFlow
  rw [heq]
  simpa using (Real.hasDerivAt_exp 0).const_mul (2 : ℝ)

/-- Repaired Riemannian Liouville theorem (`riemannianLiouville_withMetric`) agrees with
`erratum_lhs_hasDerivAt`: $\int_S \mathrm{div}_g(X)\,dV_g = 2$. -/
theorem erratum_repaired_rhs :
    (∫ z in erratumFlow 0 '' erratumOpenSet,
      TauCeti.Manifold.divergence 𝓘(ℝ, ℝ)
        (liftWithMetricField metricFourOnReal erratumFieldRaw) z
      ∂TauCeti.riemannianVolume 𝓘(ℝ, ℝ) (TauCeti.WithMetric metricFourOnReal)) = 2 := by
  obtain ⟨K, hK, hsK⟩ := subset_compact_erratumOpenSet
  have hL := riemannianLiouville_withMetric (Module.Basis.singleton Unit ℝ)
    metricFourOnReal_basis_repr (fun _ _ ↦ contDiffOn_const)
    (fun y _ ↦ by rw [Matrix.det_unique]; simp [metricFourMatrix])
    erratumFlow contMDiff_erratumFlow contDiff_id.contDiffOn
    isMIntegralCurve_erratumFlow hK hsK isOpen_erratumOpenSet.measurableSet 0
  exact hL.unique erratum_lhs_hasDerivAt

private theorem extChartAt_metricFour_apply (α z : TauCeti.WithMetric metricFourOnReal) :
    extChartAt 𝓘(ℝ, ℝ) α z = z.ofWithMetric.1 := by
  rw [TauCeti.WithMetric.extChartAt_apply]
  change (chartAt ℝ α.ofWithMetric) z.ofWithMetric = z.ofWithMetric.1
  rw [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  rfl

private theorem extChartAt_image_erratumOpenSet (α : TauCeti.WithMetric metricFourOnReal) :
    extChartAt 𝓘(ℝ, ℝ) α '' (erratumFlow 0 '' erratumOpenSet) = Set.Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    rw [extChartAt_metricFour_apply, Flow.map_zero_apply]
    exact hw
  · intro hx
    let w : TauCeti.WithMetric metricFourOnReal :=
      TauCeti.WithMetric.toWithMetric metricFourOnReal ⟨x, trivial⟩
    refine ⟨erratumFlow 0 w, ⟨w, hx, rfl⟩, ?_⟩
    rw [extChartAt_metricFour_apply, Flow.map_zero_apply]

/-- The literal RHS integral $\int_{\chi(\Phi_0(S))} \mathrm{div}_g(X)(\chi^{-1}(y))\,dy$ written in
`eq:liouville-riemannian` (`App-Geometry.tex:254-256`) evaluates to $1$. -/
theorem erratum_literal_rhs (α : TauCeti.WithMetric metricFourOnReal) :
    (∫ y in extChartAt 𝓘(ℝ, ℝ) α '' (erratumFlow 0 '' erratumOpenSet),
      TauCeti.Manifold.divergence 𝓘(ℝ, ℝ)
        (liftWithMetricField metricFourOnReal erratumFieldRaw) ((extChartAt 𝓘(ℝ, ℝ) α).symm y)
      ∂volume) = 1 := by
  rw [extChartAt_image_erratumOpenSet α]
  have hcongr :
      (∫ y in Set.Ioo (0 : ℝ) 1,
        TauCeti.Manifold.divergence 𝓘(ℝ, ℝ)
          (liftWithMetricField metricFourOnReal erratumFieldRaw)
          ((extChartAt 𝓘(ℝ, ℝ) α).symm y) ∂volume) =
      ∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) ∂volume := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    exact tauCeti_divergence_erratumField _
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal zero_le_one]

/-- **Counterexample to literal `eq:liouville-riemannian` (`App-Geometry.tex:254-256`)**:
on $(\mathbb{R}, 4\,dx^2)$ with smooth flow $\Phi_t(x) = e^t x$ of $X(x) = x$, the open interval
$S = (0, 1) \subseteq [0, 1]$ satisfies $\frac{d}{dt}\big|_{t=0} \mathrm{vol}_g(\Phi_t(S)) = 2$
(matching `erratum_repaired_rhs`), whereas the literal RHS of `eq:liouville-riemannian` equals $1$,
so `HasDerivAt ... (literal RHS) 0` is false for every chart `extChartAt 𝓘(ℝ, ℝ) α`. -/
theorem eq_liouville_riemannian_counterexample (α : TauCeti.WithMetric metricFourOnReal) :
    HasDerivAt (fun t ↦ (TauCeti.riemannianVolume 𝓘(ℝ, ℝ) (TauCeti.WithMetric metricFourOnReal)
        (erratumFlow t '' erratumOpenSet)).toReal) 2 0 ∧
      (∫ y in extChartAt 𝓘(ℝ, ℝ) α '' (erratumFlow 0 '' erratumOpenSet),
        TauCeti.Manifold.divergence 𝓘(ℝ, ℝ)
          (liftWithMetricField metricFourOnReal erratumFieldRaw) ((extChartAt 𝓘(ℝ, ℝ) α).symm y)
        ∂volume) = 1 ∧
      ¬ HasDerivAt (fun t ↦ (TauCeti.riemannianVolume 𝓘(ℝ, ℝ) (TauCeti.WithMetric metricFourOnReal)
          (erratumFlow t '' erratumOpenSet)).toReal)
        (∫ y in extChartAt 𝓘(ℝ, ℝ) α '' (erratumFlow 0 '' erratumOpenSet),
          TauCeti.Manifold.divergence 𝓘(ℝ, ℝ)
            (liftWithMetricField metricFourOnReal erratumFieldRaw)
            ((extChartAt 𝓘(ℝ, ℝ) α).symm y) ∂volume) 0 := by
  refine ⟨erratum_lhs_hasDerivAt, erratum_literal_rhs α, fun h ↦ ?_⟩
  have heq : (2 : ℝ) = 1 := by
    rw [← erratum_literal_rhs α]
    exact erratum_lhs_hasDerivAt.unique h
  norm_num at heq

end LiouvilleCounterexample

end Papers.arxiv_2405_07224
