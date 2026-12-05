module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15705.InhomogeneousLinear

import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Classical Inhomogeneous Kato Smoothing Estimate (`\eqref{eq:KatoSou}`)

This module establishes the asymmetric Morawetz Kato smoothing bound along classical
inhomogeneous solutions of the delayed Hirota–Satsuma system (`arXiv:2408.15705v1`, Section 2,
`main.tex:460–467`) and constructs the classical Kato-space trajectory `classicalInhomKato`:

1. **Kato-space trajectory**: `classicalInhomKato` packages `(u(t), v(t))` as an element of
   `KatoSpace L T` satisfying homogeneous Dirichlet boundary conditions
   (`classicalInhomKato_isZeroBoundary`).
2. **Asymmetric Morawetz bound with source**: `setIntegral_norm_grad_classicalInhom_le`
   integrates the multiplier identity with weights `(L - x)` on `u` and `x` on `v` over `(0, T)`,
   bounding `∫_0^T (‖u_x‖_{L²}² + ‖v_x‖_{L²}²) dt` by `C (‖U₀‖_H + ‖f‖_{L¹(0, T; X₀)})²`.
3. **Explicit Kato continuity constant**: `inhomKatoConst` and `norm_classicalInhomKato_le` yield
   `‖classicalInhomKato hcond T U₀ f‖_{Kato} ≤ inhomKatoConst L α β * (‖U₀‖_H + ‖f‖_{L¹})`.

## Main declarations

* `Papers.«arxiv-2408.15705».classicalInhomSpatialTraj`: spatial trajectory in `C([0, T], X₀)`.
* `Papers.«arxiv-2408.15705».classicalInhomKato`: classical inhomogeneous solution in
  `KatoSpace L T`.
* `Papers.«arxiv-2408.15705».classicalInhomKato_isZeroBoundary`: homogeneous Dirichlet boundary
  conditions on `classicalInhomKato`.
* `Papers.«arxiv-2408.15705».inhomKatoConst`: explicit Kato continuity constant.
* `Papers.«arxiv-2408.15705».norm_classicalInhomKato_le`: a priori Kato norm bound along classical
  inhomogeneous solutions.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v1`):
  * Section 2, proof of Theorem `th:KatoSou` (`main.tex:460–467`): asymmetric Morawetz estimate
    with source `(f₁, f₂)` and Kato-space continuity bound.

-/

public section

noncomputable section

open Filter IntervalSobolev MeasureTheory Set TauCeti
open scoped InnerProductSpace Real Topology

namespace Papers.arxiv_2408_15705

section ClassicalInhomKato

variable {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

private def classicalInhomGradU
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) : SpatialL2 L :=
  W1p.gradient (Wkp.firstOrder 2 (classicalInhomLiftU hcond U₀ f t))

private def classicalInhomGradV
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) : SpatialL2 L :=
  W1p.gradient (Wkp.firstOrder 2 (classicalInhomLiftV hcond U₀ f t))

private lemma continuousOn_classicalInhomGradU
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ContinuousOn (classicalInhomGradU hcond U₀ f) (Ici 0) := by
  convert (W1p.gradientL.continuous.comp (TauCeti.Wkp.firstOrderL 2).continuous).comp_continuousOn
    (continuousOn_classicalInhomLiftU hcond U₀ f) using 1
  ext t; dsimp only [classicalInhomGradU, Function.comp_def]
  rw [W1p.gradientL_apply, TauCeti.Wkp.firstOrderL_apply]

private lemma continuousOn_classicalInhomGradV
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ContinuousOn (classicalInhomGradV hcond U₀ f) (Ici 0) := by
  convert (W1p.gradientL.continuous.comp (TauCeti.Wkp.firstOrderL 2).continuous).comp_continuousOn
    (continuousOn_classicalInhomLiftV hcond U₀ f) using 1
  ext t; dsimp only [classicalInhomGradV, Function.comp_def]
  rw [W1p.gradientL_apply, TauCeti.Wkp.firstOrderL_apply]

/-- Pointwise `(u(t), v(t))` trajectory lifted into `SpatialH1Pair L` for classical forcing. -/
def classicalInhomSobolevFun
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) :
    SpatialH1Pair L :=
  SpatialH1Pair.mkPair
    (Wkp.firstOrder 2 (classicalInhomLiftU hcond U₀ f t))
    (Wkp.firstOrder 2 (classicalInhomLiftV hcond U₀ f t))

private lemma continuousOn_classicalInhomSobolevFun
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ContinuousOn (classicalInhomSobolevFun hcond U₀ f) (Ici 0) := by
  have hu := (TauCeti.Wkp.firstOrderL 2).continuous.comp_continuousOn
    (continuousOn_classicalInhomLiftU hcond U₀ f)
  have hv := (TauCeti.Wkp.firstOrderL 2).continuous.comp_continuousOn
    (continuousOn_classicalInhomLiftV hcond U₀ f)
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hu t ht)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (hv t ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2) (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  dsimp only [classicalInhomSobolevFun]
  have hsq : ‖SpatialH1Pair.mkPair
      (Wkp.firstOrder 2 (classicalInhomLiftU hcond U₀ f s))
      (Wkp.firstOrder 2 (classicalInhomLiftV hcond U₀ f s)) -
    SpatialH1Pair.mkPair
      (Wkp.firstOrder 2 (classicalInhomLiftU hcond U₀ f t))
      (Wkp.firstOrder 2 (classicalInhomLiftV hcond U₀ f t))‖ ^ 2 ≤
      (‖TauCeti.Wkp.firstOrderL 2 (classicalInhomLiftU hcond U₀ f s) -
          TauCeti.Wkp.firstOrderL 2 (classicalInhomLiftU hcond U₀ f t)‖ +
        ‖TauCeti.Wkp.firstOrderL 2 (classicalInhomLiftV hcond U₀ f s) -
          TauCeti.Wkp.firstOrderL 2 (classicalInhomLiftV hcond U₀ f t)‖) ^ 2 := by
    rw [SpatialH1Pair.norm_sq_eq, SpatialH1Pair.fst_sub, SpatialH1Pair.snd_sub,
      SpatialH1Pair.fst_mkPair, SpatialH1Pair.fst_mkPair, SpatialH1Pair.snd_mkPair,
      SpatialH1Pair.snd_mkPair, TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrderL_apply,
      TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrderL_apply]
    nlinarith [norm_nonneg (Wkp.firstOrder 2 (classicalInhomLiftU hcond U₀ f s) -
        Wkp.firstOrder 2 (classicalInhomLiftU hcond U₀ f t)),
      norm_nonneg (Wkp.firstOrder 2 (classicalInhomLiftV hcond U₀ f s) -
        Wkp.firstOrder 2 (classicalInhomLiftV hcond U₀ f t))]
  exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))

lemma memLp_classicalInhomSobolevFun (T : ℝ)
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    MemLp (classicalInhomSobolevFun hcond U₀ f) 2 (volume.restrict (Ioo 0 T)) := by
  have hcont : ContinuousOn (classicalInhomSobolevFun hcond U₀ f) (Icc 0 T) :=
    (continuousOn_classicalInhomSobolevFun hcond U₀ f).mono Icc_subset_Ici_self
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

/-- Spatial trajectory `t ↦ (u(t), v(t)) ∈ C([0, T], X₀)` of a classical inhomogeneous
solution. -/
def classicalInhomSpatialTraj (T : ℝ)
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    C(Icc 0 T, SpatialPairL2 L) where
  toFun t := HirotaSatsumaState.spatialPairCLM (classicalInhomCurve hcond U₀ f t.1)
  continuous_toFun :=
    HirotaSatsumaState.spatialPairCLM.continuous.comp
      ((continuousOn_classicalInhomCurve hcond U₀ f).comp_continuous continuous_subtype_val
        fun t ↦ t.2.1)

/-- Classical inhomogeneous solution packaged in `KatoSpace L T`. -/
def classicalInhomKato (T : ℝ) [Fact (0 < T)]
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) : KatoSpace L T :=
  KatoSpace.mkOfAeEq (classicalInhomSpatialTraj hcond T U₀ f)
    ((memLp_classicalInhomSobolevFun hcond T U₀ f).toLp _)
    (by
      have hT : 0 < T := Fact.out
      filter_upwards [(memLp_classicalInhomSobolevFun hcond T U₀ f).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with t ht htIoo
      have ht0 : 0 ≤ t := htIoo.1.le
      rw [ht, Set.projIcc_of_mem hT.le (Ioo_subset_Icc_self htIoo)]
      dsimp only [classicalInhomSpatialTraj, classicalInhomSobolevFun]
      rw [ContinuousMap.coe_mk, classicalInhomLiftU_of_nonneg hcond U₀ f ht0,
        classicalInhomLiftV_of_nonneg hcond U₀ f ht0, spatialH1PairValueCLM_apply,
        SpatialH1Pair.fst_mkPair, SpatialH1Pair.snd_mkPair, Wkp.value_firstOrder,
        Wkp.value_firstOrder, value_hsLiftU, value_hsLiftV,
        HirotaSatsumaState.spatialPairCLM_apply])

lemma classicalInhomKato_traj (T : ℝ) [Fact (0 < T)]
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    (classicalInhomKato hcond T U₀ f).traj = classicalInhomSpatialTraj hcond T U₀ f := by
  unfold classicalInhomKato; exact KatoSpace.traj_mkOfAeEq _ _ _

lemma classicalInhomKato_sobolev (T : ℝ) [Fact (0 < T)]
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    (classicalInhomKato hcond T U₀ f).sobolev =
      (memLp_classicalInhomSobolevFun hcond T U₀ f).toLp _ := by
  unfold classicalInhomKato; exact KatoSpace.sobolev_mkOfAeEq _ _ _

lemma classicalInhomKato_isZeroBoundary (T : ℝ) [Fact (0 < T)]
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    (classicalInhomKato hcond T U₀ f).IsZeroBoundary := by
  rw [KatoSpace.isZeroBoundary_iff, classicalInhomKato_sobolev]
  filter_upwards [(memLp_classicalInhomSobolevFun hcond T U₀ f).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with t ht htIoo
  rw [ht]; dsimp only [classicalInhomSobolevFun]
  rw [classicalInhomLiftU_of_nonneg hcond U₀ f htIoo.1.le,
    classicalInhomLiftV_of_nonneg hcond U₀ f htIoo.1.le,
    SpatialH1Pair.fst_mkPair, SpatialH1Pair.snd_mkPair]
  exact ⟨firstOrder_hsLiftU_mem_w1p0 _, firstOrder_hsLiftV_mem_w1p0 _⟩

private lemma affineWeight_L_sub_inner_le (u g : SpatialL2 L) :
    affineWeightBilinear L L (-1) u g ≤ L * ‖u‖ * ‖g‖ := by
  let hL : 0 < L := Fact.out
  rw [affineWeightBilinear_apply]
  have hi1 : Integrable (fun x ↦ (L + -1 * x) * u x * g x) (volume.restrict (Ioo 0 L)) :=
    integrable_weighted_mul (fun x ↦ L + -1 * x) L (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
        rw [Real.norm_of_nonneg (by linarith [hx.2])]; linarith [hx.1]) _ _
  have hi2 : Integrable (fun x ↦ L * (‖u x‖ * ‖g x‖)) (volume.restrict (Ioo 0 L)) :=
    (((Lp.memLp u).norm.integrable_mul (Lp.memLp g).norm).const_mul L)
  let ua := (Lp.memLp u).norm.toLp (fun x ↦ ‖u x‖)
  let ga := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have hua_norm : ‖ua‖ = ‖u‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact congrArg ENNReal.toReal
      ((eLpNorm_congr_ae (Lp.memLp u).norm.coeFn_toLp).trans
        (eLpNorm_norm (⇑u) (Lp.aestronglyMeasurable u)))
  have hga_norm : ‖ga‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact congrArg ENNReal.toReal
      ((eLpNorm_congr_ae (Lp.memLp g).norm.coeFn_toLp).trans
        (eLpNorm_norm (⇑g) (Lp.aestronglyMeasurable g)))
  have hinner_eq : ∫ x in Ioo 0 L, ‖u x‖ * ‖g x‖ = ⟪ua, ga⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  calc ∫ x in Ioo 0 L, (L + -1 * x) * u x * g x
      ≤ ∫ x in Ioo 0 L, L * (‖u x‖ * ‖g x‖) := by
        refine integral_mono_ae hi1 hi2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hw : 0 ≤ L + -1 * x := by linarith [hx.2]
        calc (L + -1 * x) * u x * g x
            ≤ |(L + -1 * x) * u x * g x| := le_abs_self _
          _ = (L + -1 * x) * (‖u x‖ * ‖g x‖) := by
              rw [abs_mul, abs_mul, abs_of_nonneg hw, Real.norm_eq_abs, Real.norm_eq_abs,
                mul_assoc]
          _ ≤ L * (‖u x‖ * ‖g x‖) :=
              mul_le_mul_of_nonneg_right (by linarith [hx.1])
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = L * ∫ x in Ioo 0 L, ‖u x‖ * ‖g x‖ := MeasureTheory.integral_const_mul _ _
    _ ≤ L * (‖u‖ * ‖g‖) := by
        rw [hinner_eq, ← hua_norm, ← hga_norm]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm ua ga) hL.le
    _ = L * ‖u‖ * ‖g‖ := by ring

private lemma affineWeight_id_inner_le (u g : SpatialL2 L) :
    affineWeightBilinear L 0 1 u g ≤ L * ‖u‖ * ‖g‖ := by
  let hL : 0 < L := Fact.out
  rw [affineWeightBilinear_apply]
  have hi1 : Integrable (fun x ↦ (0 + 1 * x) * u x * g x) (volume.restrict (Ioo 0 L)) :=
    integrable_weighted_mul (fun x ↦ 0 + 1 * x) L (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
        rw [Real.norm_of_nonneg (by linarith [hx.1])]; linarith [hx.2]) _ _
  have hi2 : Integrable (fun x ↦ L * (‖u x‖ * ‖g x‖)) (volume.restrict (Ioo 0 L)) :=
    (((Lp.memLp u).norm.integrable_mul (Lp.memLp g).norm).const_mul L)
  let ua := (Lp.memLp u).norm.toLp (fun x ↦ ‖u x‖)
  let ga := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have hua_norm : ‖ua‖ = ‖u‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact congrArg ENNReal.toReal
      ((eLpNorm_congr_ae (Lp.memLp u).norm.coeFn_toLp).trans
        (eLpNorm_norm (⇑u) (Lp.aestronglyMeasurable u)))
  have hga_norm : ‖ga‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact congrArg ENNReal.toReal
      ((eLpNorm_congr_ae (Lp.memLp g).norm.coeFn_toLp).trans
        (eLpNorm_norm (⇑g) (Lp.aestronglyMeasurable g)))
  have hinner_eq : ∫ x in Ioo 0 L, ‖u x‖ * ‖g x‖ = ⟪ua, ga⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  calc ∫ x in Ioo 0 L, (0 + 1 * x) * u x * g x
      ≤ ∫ x in Ioo 0 L, L * (‖u x‖ * ‖g x‖) := by
        refine integral_mono_ae hi1 hi2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hw : 0 ≤ 0 + 1 * x := by linarith [hx.1]
        calc (0 + 1 * x) * u x * g x
            ≤ |(0 + 1 * x) * u x * g x| := le_abs_self _
          _ = (0 + 1 * x) * (‖u x‖ * ‖g x‖) := by
              rw [abs_mul, abs_mul, abs_of_nonneg hw, Real.norm_eq_abs, Real.norm_eq_abs,
                mul_assoc]
          _ ≤ L * (‖u x‖ * ‖g x‖) :=
              mul_le_mul_of_nonneg_right (by linarith [hx.2])
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = L * ∫ x in Ioo 0 L, ‖u x‖ * ‖g x‖ := MeasureTheory.integral_const_mul _ _
    _ ≤ L * (‖u‖ * ‖g‖) := by
        rw [hinner_eq, ← hua_norm, ← hga_norm]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm ua ga) hL.le
    _ = L * ‖u‖ * ‖g‖ := by ring

omit [Fact (0 < L)] in
private lemma spatial_norm_mul_add_le
    (U : HirotaSatsumaState L β h) (f : SpatialPairL2 L) :
    ‖U.u‖ * ‖SpatialPairL2.fst f‖ + ‖U.v‖ * ‖SpatialPairL2.snd f‖ ≤ ‖U‖ * ‖f‖ := by
  let hβ : 0 < β := Fact.out; let hh : 0 < h := Fact.out
  have hU_sq : ‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    have h1 := HirotaSatsumaState.norm_sq_eq U
    have h2 : 0 ≤ β * h * ‖U.z‖ ^ 2 := by positivity
    linarith only [h1, h2]
  have hF_sq : ‖SpatialPairL2.fst f‖ ^ 2 + ‖SpatialPairL2.snd f‖ ^ 2 = ‖f‖ ^ 2 :=
    (SpatialPairL2.norm_sq_eq f).symm
  have hsq : (‖U.u‖ * ‖SpatialPairL2.fst f‖ + ‖U.v‖ * ‖SpatialPairL2.snd f‖) ^ 2 ≤
      (‖U‖ * ‖f‖) ^ 2 := by
    have hid : (‖U.u‖ * ‖SpatialPairL2.fst f‖ + ‖U.v‖ * ‖SpatialPairL2.snd f‖) ^ 2 +
        (‖U.u‖ * ‖SpatialPairL2.snd f‖ - ‖U.v‖ * ‖SpatialPairL2.fst f‖) ^ 2 =
        (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2) *
          (‖SpatialPairL2.fst f‖ ^ 2 + ‖SpatialPairL2.snd f‖ ^ 2) := by ring
    have hnn1 : 0 ≤ (‖U.u‖ * ‖SpatialPairL2.snd f‖ - ‖U.v‖ * ‖SpatialPairL2.fst f‖) ^ 2 :=
      sq_nonneg _
    have hnn2 : 0 ≤ ‖SpatialPairL2.fst f‖ ^ 2 + ‖SpatialPairL2.snd f‖ ^ 2 := by positivity
    nlinarith only [hU_sq, hF_sq, hid, hnn1, hnn2]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma setIntegral_norm_grad_classicalInhom_le (T : ℝ) [Fact (0 < T)]
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ∫ t in Ioo 0 T,
      (‖classicalInhomGradU hcond U₀ f t‖ ^ 2 + ‖classicalInhomGradV hcond U₀ f t‖ ^ 2) ≤
      (4 / 3 : ℝ) *
        (5 * L / 2 + (L / 2) * (α ^ 2 + β ^ 2) * (5 / (2 * dissipationConst α β)) + 2 * L) *
        (‖(U₀ : HirotaSatsumaState L β h)‖ + ‖classicalForcingToLp L α β h T f‖) ^ 2 := by
  let hL : 0 < L := Fact.out; let hβ : 0 < β := Fact.out; let hh : 0 < h := Fact.out
  let hT : 0 < T := Fact.out
  let A := ‖(U₀ : HirotaSatsumaState L β h)‖
  let B := ‖classicalForcingToLp L α β h T f‖
  let U := classicalInhomCurve hcond U₀ f
  let Bu := affineWeightBilinear L L (-1)
  let Bv := affineWeightBilinear L 0 1
  let F : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Bu (U t).u (U t).u + (1 / 2 : ℝ) * Bv (U t).v (U t).v
  let F' : ℝ → ℝ := fun t ↦
    -(3 / 4 : ℝ) * ‖classicalInhomGradU hcond U₀ f t‖ ^ 2 -
      (3 / 2 : ℝ) * ‖classicalInhomGradV hcond U₀ f t‖ ^ 2 +
      (L / 2 : ℝ) *
        (α * classicalInhomUxL hcond U₀ f t +
          β * classicalInhomZ1 hcond U₀ f t) ^ 2 +
      (Bu (U t).u (SpatialPairL2.fst (f.toFun t)) +
        Bv (U t).v (SpatialPairL2.snd (f.toFun t)))
  have hU_cont : ContinuousOn U (Icc 0 T) :=
    (continuousOn_classicalInhomCurve hcond U₀ f).mono Icc_subset_Ici_self
  have hu_cont : ContinuousOn (fun t ↦ (U t).u) (Icc 0 T) := by
    simpa only [Function.comp_def, HirotaSatsumaState.uCLM_apply] using
      HirotaSatsumaState.uCLM.continuous.comp_continuousOn hU_cont
  have hv_cont : ContinuousOn (fun t ↦ (U t).v) (Icc 0 T) := by
    simpa only [Function.comp_def, HirotaSatsumaState.vCLM_apply] using
      HirotaSatsumaState.vCLM.continuous.comp_continuousOn hU_cont
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    (continuous_const.continuousOn.mul
      (Bu.isBoundedBilinearMap.continuous.comp_continuousOn (hu_cont.prodMk hu_cont))).add
      (continuous_const.continuousOn.mul
        (Bv.isBoundedBilinearMap.continuous.comp_continuousOn (hv_cont.prodMk hv_cont)))
  have hgu_cont : ContinuousOn (fun t ↦ ‖classicalInhomGradU hcond U₀ f t‖ ^ 2) (Icc 0 T) :=
    ((continuousOn_classicalInhomGradU hcond U₀ f).mono Icc_subset_Ici_self).norm.pow 2
  have hgv_cont : ContinuousOn (fun t ↦ ‖classicalInhomGradV hcond U₀ f t‖ ^ 2) (Icc 0 T) :=
    ((continuousOn_classicalInhomGradV hcond U₀ f).mono Icc_subset_Ici_self).norm.pow 2
  have htr_cont : ContinuousOn (fun t ↦
      (α * classicalInhomUxL hcond U₀ f t +
        β * classicalInhomZ1 hcond U₀ f t) ^ 2) (Icc 0 T) :=
    ((continuous_const.continuousOn.mul
        ((continuousOn_classicalInhomUxL hcond U₀ f).mono Icc_subset_Ici_self)).add
      (continuous_const.continuousOn.mul
        ((continuousOn_classicalInhomZ1 hcond U₀ f).mono Icc_subset_Ici_self))).pow 2
  have hsrc_cont : ContinuousOn (fun t ↦
      Bu (U t).u (SpatialPairL2.fst (f.toFun t)) +
        Bv (U t).v (SpatialPairL2.snd (f.toFun t))) (Icc 0 T) := by
    have h1 : ContinuousOn (fun t ↦ Bu (U t).u (SpatialPairL2.fst (f.toFun t))) (Icc 0 T) := by
      simpa only [Function.comp_def, SpatialPairL2.fstCLM_apply] using
        Bu.isBoundedBilinearMap.continuous.comp_continuousOn
          (hu_cont.prodMk ((SpatialPairL2.fstCLM L).continuous.comp_continuousOn
            f.continuous_toFun.continuousOn))
    have h2 : ContinuousOn (fun t ↦ Bv (U t).v (SpatialPairL2.snd (f.toFun t))) (Icc 0 T) := by
      simpa only [Function.comp_def, SpatialPairL2.sndCLM_apply] using
        Bv.isBoundedBilinearMap.continuous.comp_continuousOn
          (hv_cont.prodMk ((SpatialPairL2.sndCLM L).continuous.comp_continuousOn
            f.continuous_toFun.continuousOn))
    exact h1.add h2
  have hF'_cont : ContinuousOn F' (Icc 0 T) :=
    (((continuous_const.continuousOn.mul hgu_cont).sub
      (continuous_const.continuousOn.mul hgv_cont)).add
      (continuous_const.continuousOn.mul htr_cont)).add hsrc_cont
  have hF_der : ∀ t ∈ Ioo 0 T, HasDerivAt F (F' t) t := by
    intro t ht
    have hUt := classicalInhomCurve_mem_domain hcond U₀ f ht.1.le
    have hderU := hasDerivAt_classicalInhomCurve hcond U₀ f ht.1
    have hBu_symm : ∀ f g : SpatialL2 L, Bu f g = Bu g f := fun f g ↦ by
      rw [affineWeightBilinear_apply, affineWeightBilinear_apply]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hBv_symm : ∀ f g : SpatialL2 L, Bv f g = Bv g f := fun f g ↦ by
      rw [affineWeightBilinear_apply, affineWeightBilinear_apply]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hdu := hasDerivAt_half_weighted_sq Bu hBu_symm
      (HirotaSatsumaState.uCLM.hasFDerivAt.comp_hasDerivAt t hderU)
    have hdv := hasDerivAt_half_weighted_sq Bv hBv_symm
      (HirotaSatsumaState.vCLM.hasFDerivAt.comp_hasDerivAt t hderU)
    have hsum := hdu.add hdv
    convert hsum using 1
    · funext s
      simp only [F, U, Pi.add_apply, Function.comp_def, HirotaSatsumaState.uCLM_apply,
        HirotaSatsumaState.vCLM_apply]
    dsimp only [F', Function.comp_def]
    rw [map_add HirotaSatsumaState.uCLM, map_add HirotaSatsumaState.vCLM,
      HirotaSatsumaState.uCLM_apply, HirotaSatsumaState.uCLM_apply,
      HirotaSatsumaState.uCLM_apply, HirotaSatsumaState.vCLM_apply,
      HirotaSatsumaState.vCLM_apply, HirotaSatsumaState.vCLM_apply,
      hsGenerator_u, hsGenerator_v, HirotaSatsumaState.u_ofSpatialPairCLM,
      HirotaSatsumaState.v_ofSpatialPairCLM]
    have hbu_lin : Bu (U t).u ((1 / 2 : ℝ) • thirdDerivLpL 0 L (hsLiftU hUt)) =
        -(3 / 4 : ℝ) * ‖classicalInhomGradU hcond U₀ f t‖ ^ 2 := by
      rw [affineWeightBilinear_apply]
      have hcongr : ∫ x in Ioo 0 L, (L + -1 * x) * (U t).u x *
          ((1 / 2 : ℝ) • thirdDerivLpL 0 L (hsLiftU hUt)) x =
          (1 / 2 : ℝ) * ∫ x in Ioo 0 L,
            (L + -1 * x) * Wkp.value 3 (hsLiftU hUt) x * thirdDerivLpL 0 L (hsLiftU hUt) x := by
        rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (thirdDerivLpL 0 L (hsLiftU hUt))] with x hx
        rw [← value_hsLiftU hUt, hx, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcongr, setIntegral_affine_mul_value_mul_thirdDerivLpL_of_mem_w1p0 hL L (-1)
        (firstOrder_hsLiftU_mem_w1p0 hUt), derivRep_hsLiftU_left hUt, setIntegral_sq_eq_norm_sq]
      dsimp only [classicalInhomGradU]
      rw [classicalInhomLiftU_of_nonneg hcond U₀ f ht.1.le]; ring
    have hbv_lin : Bv (U t).v (-(thirdDerivLpL 0 L (hsLiftV hUt))) =
        -(3 / 2 : ℝ) * ‖classicalInhomGradV hcond U₀ f t‖ ^ 2 +
          (L / 2 : ℝ) *
            (α * classicalInhomUxL hcond U₀ f t +
              β * classicalInhomZ1 hcond U₀ f t) ^ 2 := by
      rw [affineWeightBilinear_apply]
      have hcongr : ∫ x in Ioo 0 L, (0 + 1 * x) * (U t).v x *
          (-(thirdDerivLpL 0 L (hsLiftV hUt))) x =
          -∫ x in Ioo 0 L,
            (0 + 1 * x) * Wkp.value 3 (hsLiftV hUt) x * thirdDerivLpL 0 L (hsLiftV hUt) x := by
        rw [← integral_neg]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg (thirdDerivLpL 0 L (hsLiftV hUt))] with x hx
        rw [← value_hsLiftV hUt, hx, Pi.neg_apply]; ring
      rw [hcongr, setIntegral_affine_mul_value_mul_thirdDerivLpL_of_mem_w1p0 hL 0 1
        (firstOrder_hsLiftV_mem_w1p0 hUt), derivRep_hsLiftV_right hUt, setIntegral_sq_eq_norm_sq]
      dsimp only [classicalInhomGradV]
      rw [classicalInhomUxL_def, classicalInhomZ1_def,
        classicalInhomLiftU_of_nonneg hcond U₀ f ht.1.le,
        classicalInhomLiftV_of_nonneg hcond U₀ f ht.1.le,
        classicalInhomLiftZ_of_nonneg hcond U₀ f ht.1.le]; ring
    rw [map_add (Bu (classicalInhomCurve hcond U₀ f t).u),
      map_add (Bv (classicalInhomCurve hcond U₀ f t).v), hbu_lin, hbv_lin]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cont hF_der
    (hF'_cont.intervalIntegrable_of_Icc hT.le)
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hftc
  have hi_gu := ((hgu_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self).const_mul
    (-(3 / 4 : ℝ))
  have hi_gv := ((hgv_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self).const_mul
    (3 / 2 : ℝ)
  have hi_tr := ((htr_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self).const_mul
    (L / 2 : ℝ)
  have hi_src := (hsrc_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hs1 := integral_sub hi_gu hi_gv
  have hs2 := integral_add (hi_gu.sub hi_gv) hi_tr
  have hs3 := integral_add ((hi_gu.sub hi_gv).add hi_tr) hi_src
  simp only [Pi.sub_apply, Pi.add_apply, MeasureTheory.integral_const_mul] at hs1 hs2 hs3
  have hF_split : ∫ t in Ioo 0 T, F' t =
      (-(3 / 4 : ℝ) * ∫ t in Ioo 0 T, ‖classicalInhomGradU hcond U₀ f t‖ ^ 2) -
        ((3 / 2 : ℝ) * ∫ t in Ioo 0 T, ‖classicalInhomGradV hcond U₀ f t‖ ^ 2) +
        ((L / 2 : ℝ) * ∫ t in Ioo 0 T,
          (α * classicalInhomUxL hcond U₀ f t +
            β * classicalInhomZ1 hcond U₀ f t) ^ 2) +
        ∫ t in Ioo 0 T, (Bu (U t).u (SpatialPairL2.fst (f.toFun t)) +
          Bv (U t).v (SpatialPairL2.snd (f.toFun t))) := by
    change ∫ t in Ioo 0 T,
      ((-(3 / 4 : ℝ) * ‖classicalInhomGradU hcond U₀ f t‖ ^ 2 -
          (3 / 2 : ℝ) * ‖classicalInhomGradV hcond U₀ f t‖ ^ 2) +
        (L / 2 : ℝ) *
          (α * classicalInhomUxL hcond U₀ f t +
            β * classicalInhomZ1 hcond U₀ f t) ^ 2) +
        (Bu (U t).u (SpatialPairL2.fst (f.toFun t)) +
          Bv (U t).v (SpatialPairL2.snd (f.toFun t))) = _
    linarith
  have hFT_nn : 0 ≤ F T := by
    dsimp only [F]; rw [affineWeightBilinear_apply, affineWeightBilinear_apply]
    refine add_nonneg
      (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_))
      (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_))
    · have hw : 0 ≤ L + -1 * x := by linarith [hx.2]
      have hsq : 0 ≤ (U T).u x * (U T).u x := mul_self_nonneg _
      nlinarith
    · have hw : 0 ≤ 0 + 1 * x := by linarith [hx.1]
      have hsq : 0 ≤ (U T).v x * (U T).v x := mul_self_nonneg _
      nlinarith
  have hF0_le : F 0 ≤ (5 * L / 2 : ℝ) * (A + B) ^ 2 := by
    have hsp_le := weighted_spatial_diff_le_half_L
      (fun x ↦ L - x) (fun x : ℝ ↦ x) (by fun_prop) (by fun_prop)
      (fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩) (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
      (U 0) 0
    have hF0_eq : F 0 = -(1 / 2 : ℝ) * ∫ x in Ioo 0 L,
        ((L - x) * (((0 : HirotaSatsumaState L β h).u x) ^ 2 - ((U 0).u x) ^ 2) +
          x * (((0 : HirotaSatsumaState L β h).v x) ^ 2 - ((U 0).v x) ^ 2)) := by
      dsimp only [F]; rw [affineWeightBilinear_apply, affineWeightBilinear_apply]
      have hu0 : (0 : HirotaSatsumaState L β h).u = 0 := rfl
      have hv0 : (0 : HirotaSatsumaState L β h).v = 0 := rfl
      have hcongr : ∫ x in Ioo 0 L,
          ((L - x) * (((0 : HirotaSatsumaState L β h).u x) ^ 2 - ((U 0).u x) ^ 2) +
            x * (((0 : HirotaSatsumaState L β h).v x) ^ 2 - ((U 0).v x) ^ 2)) =
          -(∫ x in Ioo 0 L,
            ((L + -1 * x) * (U 0).u x * (U 0).u x + (0 + 1 * x) * (U 0).v x * (U 0).v x)) := by
        rw [← integral_neg]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L))] with x hz
        rw [hu0, hv0, hz, Pi.zero_apply]; ring
      have hbu0 : Integrable (fun x ↦ (L + -1 * x) * (U 0).u x * (U 0).u x)
          (volume.restrict (Ioo 0 L)) :=
        integrable_weighted_mul (fun x ↦ L + -1 * x) L (by fun_prop)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
            rw [Real.norm_of_nonneg (by linarith [hx.2])]; linarith [hx.1]) _ _
      have hbv0 : Integrable (fun x ↦ (0 + 1 * x) * (U 0).v x * (U 0).v x)
          (volume.restrict (Ioo 0 L)) :=
        integrable_weighted_mul (fun x ↦ 0 + 1 * x) L (by fun_prop)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
            rw [Real.norm_of_nonneg (by linarith [hx.1])]; linarith [hx.2]) _ _
      rw [hcongr, integral_add hbu0 hbv0]; ring
    have hU0_le : ‖U 0‖ ≤ 2 * (A + B) := by
      have h0 : U 0 = (U₀ : HirotaSatsumaState L β h) :=
        classicalInhomCurve_zero hcond U₀ f
      rw [h0]
      have hnn1 : 0 ≤ A := norm_nonneg _
      have hnn2 : 0 ≤ B := norm_nonneg _
      linarith only [hnn1, hnn2]
    rw [hF0_eq]
    calc -(1 / 2 : ℝ) * ∫ x in Ioo 0 L,
          ((L - x) * (((0 : HirotaSatsumaState L β h).u x) ^ 2 - ((U 0).u x) ^ 2) +
            x * (((0 : HirotaSatsumaState L β h).v x) ^ 2 - ((U 0).v x) ^ 2))
        ≤ (L / 2 : ℝ) * ‖U 0‖ ^ 2 := hsp_le
      _ ≤ (L / 2 : ℝ) * (2 * (A + B)) ^ 2 := by
          gcongr
      _ ≤ (5 * L / 2 : ℝ) * (A + B) ^ 2 := by
          have : 0 ≤ L * (A + B) ^ 2 := by positivity
          linarith
  have htr_le : (L / 2 : ℝ) * ∫ t in Ioo 0 T,
      (α * classicalInhomUxL hcond U₀ f t +
        β * classicalInhomZ1 hcond U₀ f t) ^ 2 ≤
      (L / 2 : ℝ) * (α ^ 2 + β ^ 2) * (5 / (2 * dissipationConst α β)) * (A + B) ^ 2 := by
    have hcs : ∫ t in Ioo 0 T,
        (α * classicalInhomUxL hcond U₀ f t +
          β * classicalInhomZ1 hcond U₀ f t) ^ 2 ≤
        (α ^ 2 + β ^ 2) * ∫ t in Ioo 0 T,
          ((classicalInhomUxL hcond U₀ f t) ^ 2 +
            (classicalInhomZ1 hcond U₀ f t) ^ 2) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (htr_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((((((continuousOn_classicalInhomUxL hcond U₀ f).mono Icc_subset_Ici_self).pow 2).add
          (((continuousOn_classicalInhomZ1 hcond U₀ f).mono Icc_subset_Ici_self).pow
            2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _)
        measurableSet_Ioo fun t _ ↦ ?_
      nlinarith [sq_nonneg (α * classicalInhomZ1 hcond U₀ f t -
        β * classicalInhomUxL hcond U₀ f t)]
    have htr_sum := norm_sq_classicalInhomTraces_le hcond T U₀ f
    have h1 := Lp.integral_norm_sq_eq_norm_sq
      ((memLp_classicalInhomTraceUx hcond T U₀ f).toLp _)
    have h2 := Lp.integral_norm_sq_eq_norm_sq
      ((memLp_classicalInhomTraceZ1 hcond T U₀ f).toLp _)
    have hc1 : ‖(memLp_classicalInhomTraceUx hcond T U₀ f).toLp _‖ ^ 2 =
        ∫ r in Ioo 0 T, (classicalInhomUxL hcond U₀ f r) ^ 2 := by
      rw [← h1]; refine integral_congr_ae ?_
      filter_upwards [(memLp_classicalInhomTraceUx hcond T U₀ f).coeFn_toLp] with r hr
      rw [hr, Real.norm_eq_abs, sq_abs]
    have hc2 : ‖(memLp_classicalInhomTraceZ1 hcond T U₀ f).toLp _‖ ^ 2 =
        ∫ r in Ioo 0 T, (classicalInhomZ1 hcond U₀ f r) ^ 2 := by
      rw [← h2]; refine integral_congr_ae ?_
      filter_upwards [(memLp_classicalInhomTraceZ1 hcond T U₀ f).coeFn_toLp] with r hr
      rw [hr, Real.norm_eq_abs, sq_abs]
    have hi1 : IntegrableOn (fun r ↦ (classicalInhomUxL hcond U₀ f r) ^ 2)
        (Ioo 0 T) volume :=
      (((continuousOn_classicalInhomUxL hcond U₀ f).mono Icc_subset_Ici_self).pow
        2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun r ↦ (classicalInhomZ1 hcond U₀ f r) ^ 2)
        (Ioo 0 T) volume :=
      (((continuousOn_classicalInhomZ1 hcond U₀ f).mono Icc_subset_Ici_self).pow
        2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have htr_nn : 0 ≤ ‖(memLp_classicalInhomTraceVx0 hcond T U₀ f).toLp _‖ ^ 2 := sq_nonneg _
    have hsub : ∫ t in Ioo 0 T,
        ((classicalInhomUxL hcond U₀ f t) ^ 2 +
          (classicalInhomZ1 hcond U₀ f t) ^ 2) ≤
        (5 / (2 * dissipationConst α β)) * (A + B) ^ 2 := by
      rw [integral_add hi1 hi2, ← hc1, ← hc2]; linarith
    calc (L / 2 : ℝ) * ∫ t in Ioo 0 T,
          (α * classicalInhomUxL hcond U₀ f t +
            β * classicalInhomZ1 hcond U₀ f t) ^ 2
        ≤ (L / 2 : ℝ) * ((α ^ 2 + β ^ 2) *
            ((5 / (2 * dissipationConst α β)) * (A + B) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hsub (by positivity)))
            (by positivity)
      _ = _ := by ring
  have hsrc_le : ∫ t in Ioo 0 T, (Bu (U t).u (SpatialPairL2.fst (f.toFun t)) +
      Bv (U t).v (SpatialPairL2.snd (f.toFun t))) ≤ 2 * L * (A + B) ^ 2 := by
    have hpt : ∀ t ∈ Ioo 0 T, Bu (U t).u (SpatialPairL2.fst (f.toFun t)) +
        Bv (U t).v (SpatialPairL2.snd (f.toFun t)) ≤ L * (2 * (A + B)) * ‖f.toFun t‖ := by
      intro t ht
      have hbu_le := affineWeight_L_sub_inner_le (U t).u (SpatialPairL2.fst (f.toFun t))
      have hbv_le := affineWeight_id_inner_le (U t).v (SpatialPairL2.snd (f.toFun t))
      have hcs2 := spatial_norm_mul_add_le (U t) (f.toFun t)
      have hUt_le : ‖U t‖ ≤ 2 * (A + B) := by
        dsimp only [U]
        rw [← classicalInhomTraj_apply hcond T U₀ f ⟨t, ht.1.le, ht.2.le⟩]
        exact (ContinuousMap.norm_coe_le_norm (classicalInhomTraj hcond T U₀ f)
          ⟨t, ht.1.le, ht.2.le⟩).trans (norm_classicalInhomTraj_le hcond T U₀ f)
      have hsum_le : Bu (U t).u (SpatialPairL2.fst (f.toFun t)) +
            Bv (U t).v (SpatialPairL2.snd (f.toFun t)) ≤
          L * (‖(U t).u‖ * ‖SpatialPairL2.fst (f.toFun t)‖ +
            ‖(U t).v‖ * ‖SpatialPairL2.snd (f.toFun t)‖) := by
        dsimp only [Bu, Bv]
        linarith only [hbu_le, hbv_le]
      calc Bu (U t).u (SpatialPairL2.fst (f.toFun t)) +
            Bv (U t).v (SpatialPairL2.snd (f.toFun t))
          ≤ L * (‖(U t).u‖ * ‖SpatialPairL2.fst (f.toFun t)‖ +
              ‖(U t).v‖ * ‖SpatialPairL2.snd (f.toFun t)‖) := hsum_le
        _ ≤ L * (‖U t‖ * ‖f.toFun t‖) := mul_le_mul_of_nonneg_left hcs2 hL.le
        _ ≤ L * ((2 * (A + B)) * ‖f.toFun t‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUt_le (norm_nonneg _)) hL.le
        _ = L * (2 * (A + B)) * ‖f.toFun t‖ := by ring
    have h1 := setIntegral_mono_on hi_src
      ((continuous_const.mul f.continuous_toFun.norm).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) measurableSet_Ioo hpt
    dsimp only [Pi.mul_apply] at h1
    have h2 : ∫ t in Ioo 0 T, L * (2 * (A + B)) * ‖f.toFun t‖ = L * (2 * (A + B)) * B := by
      rw [MeasureTheory.integral_const_mul, ← norm_classicalForcingToLp_eq_setIntegral]
    have h3 : L * (2 * (A + B)) * B ≤ 2 * L * (A + B) ^ 2 := by
      have h4 : 0 ≤ 2 * L * (A + B) * A := by positivity
      linarith only [h4]
    linarith only [h1, h2, h3]
  have hnonneg_v : 0 ≤ ∫ t in Ioo 0 T, ‖classicalInhomGradV hcond U₀ f t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hadd_g : ∫ t in Ioo 0 T,
      (‖classicalInhomGradU hcond U₀ f t‖ ^ 2 + ‖classicalInhomGradV hcond U₀ f t‖ ^ 2) =
      (∫ t in Ioo 0 T, ‖classicalInhomGradU hcond U₀ f t‖ ^ 2) +
        ∫ t in Ioo 0 T, ‖classicalInhomGradV hcond U₀ f t‖ ^ 2 :=
    integral_add (hgu_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hgv_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  rw [hadd_g]
  change (∫ t in Ioo 0 T, ‖classicalInhomGradU hcond U₀ f t‖ ^ 2) +
      ∫ t in Ioo 0 T, ‖classicalInhomGradV hcond U₀ f t‖ ^ 2 ≤
    (4 / 3 : ℝ) *
      (5 * L / 2 + (L / 2) * (α ^ 2 + β ^ 2) * (5 / (2 * dissipationConst α β)) + 2 * L) *
      (A + B) ^ 2
  rw [hF_split] at hftc
  dsimp only [F] at hftc hFT_nn hF0_le
  have hsum_rhs :
      5 * L / 2 * (A + B) ^ 2 +
        (L / 2) * (α ^ 2 + β ^ 2) * (5 / (2 * dissipationConst α β)) * (A + B) ^ 2 +
        2 * L * (A + B) ^ 2 =
      (5 * L / 2 + (L / 2) * (α ^ 2 + β ^ 2) * (5 / (2 * dissipationConst α β)) + 2 * L) *
        (A + B) ^ 2 := by ring
  rw [mul_assoc (4 / 3 : ℝ), ← hsum_rhs, mul_add, mul_add]
  linarith only [hftc, hFT_nn, hF0_le, htr_le, hsrc_le, hnonneg_v]

/-- Explicit Kato-space continuity constant for the inhomogeneous linear problem
`\eqref{eq:KatoSou}` (`Theorem th:KatoSou`). -/
def inhomKatoConst (L α β : ℝ) : ℝ :=
  2 + Real.sqrt ((4 / 3 : ℝ) *
    (5 * L / 2 + (L / 2) * (α ^ 2 + β ^ 2) * (5 / (2 * dissipationConst α β)) + 2 * L))

/-- Positivity of `inhomKatoConst L α β` under `0 < L`, `0 < β`, and `IsAdmissibleGain α β`. -/
theorem inhomKatoConst_pos {L α β : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hcond : IsAdmissibleGain α β) : 0 < inhomKatoConst L α β := by
  have hK : 0 < dissipationConst α β := dissipationConst_pos hβ hcond
  unfold inhomKatoConst; positivity

/-- A priori Kato-space bound along classical inhomogeneous solutions (`Theorem th:KatoSou`,
`\eqref{eq:KatoSou}`). -/
lemma norm_classicalInhomKato_le (T : ℝ) [Fact (0 < T)]
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ‖classicalInhomKato hcond T U₀ f‖ ≤
      inhomKatoConst L α β *
        (‖(U₀ : HirotaSatsumaState L β h)‖ + ‖classicalForcingToLp L α β h T f‖) := by
  let hL : 0 < L := Fact.out; let hβ : 0 < β := Fact.out; let hT : 0 < T := Fact.out
  let A := ‖(U₀ : HirotaSatsumaState L β h)‖
  let B := ‖classicalForcingToLp L α β h T f‖
  let C₂ := (4 / 3 : ℝ) *
    (5 * L / 2 + (L / 2) * (α ^ 2 + β ^ 2) * (5 / (2 * dissipationConst α β)) + 2 * L)
  have hK : 0 < dissipationConst α β := dissipationConst_pos hβ hcond
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have htraj : ‖(classicalInhomKato hcond T U₀ f).traj‖ ≤ 2 * (A + B) := by
    rw [classicalInhomKato_traj]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
    dsimp only [classicalInhomSpatialTraj]
    have hsp : ‖HirotaSatsumaState.spatialPairCLM (classicalInhomCurve hcond U₀ f t.1)‖ ≤
        ‖classicalInhomCurve hcond U₀ f t.1‖ := by
      rw [HirotaSatsumaState.spatialPairCLM_apply]
      have hsq : ‖SpatialPairL2.mkPair (classicalInhomCurve hcond U₀ f t.1).u
          (classicalInhomCurve hcond U₀ f t.1).v‖ ^ 2 ≤
          ‖classicalInhomCurve hcond U₀ f t.1‖ ^ 2 := by
        rw [SpatialPairL2.norm_sq_mkPair, HirotaSatsumaState.norm_sq_eq]
        have hh : 0 < h := Fact.out
        linarith [mul_nonneg (mul_nonneg hβ.le hh.le)
          (sq_nonneg ‖(classicalInhomCurve hcond U₀ f t.1).z‖)]
      nlinarith [norm_nonneg (SpatialPairL2.mkPair (classicalInhomCurve hcond U₀ f t.1).u
          (classicalInhomCurve hcond U₀ f t.1).v),
        norm_nonneg (classicalInhomCurve hcond U₀ f t.1)]
    exact hsp.trans ((show ‖classicalInhomCurve hcond U₀ f t.1‖ ≤
        ‖classicalInhomTraj hcond T U₀ f‖ from by
      rw [← classicalInhomTraj_apply hcond T U₀ f t]
      exact ContinuousMap.norm_coe_le_norm (classicalInhomTraj hcond T U₀ f) t).trans
      (norm_classicalInhomTraj_le hcond T U₀ f))
  have hderiv_sq : ‖(classicalInhomKato hcond T U₀ f).spatialDeriv‖ ^ 2 ≤
      (Real.sqrt C₂ * (A + B)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC₂_nn]
    have heq : ‖(classicalInhomKato hcond T U₀ f).spatialDeriv‖ ^ 2 =
        ∫ t in Ioo 0 T,
          (‖classicalInhomGradU hcond U₀ f t‖ ^ 2 + ‖classicalInhomGradV hcond U₀ f t‖ ^ 2) := by
      rw [show (classicalInhomKato hcond T U₀ f).spatialDeriv =
        bochnerSpatialGradCLM L T ((memLp_classicalInhomSobolevFun hcond T U₀ f).toLp _) from by
          unfold classicalInhomKato; exact KatoSpace.spatialDeriv_mkOfAeEq _ _ _,
        ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [bochnerSpatialGradCLM_apply_ae L T
          ((memLp_classicalInhomSobolevFun hcond T U₀ f).toLp _),
        (memLp_classicalInhomSobolevFun hcond T U₀ f).coeFn_toLp] with t h1 h2
      rw [h1, h2]; dsimp only [classicalInhomSobolevFun, classicalInhomGradU, classicalInhomGradV]
      rw [spatialH1PairGradCLM_apply, SpatialPairL2.norm_sq_mkPair,
        SpatialH1Pair.fst_mkPair, SpatialH1Pair.snd_mkPair]
    rw [heq]; exact setIntegral_norm_grad_classicalInhom_le hcond T U₀ f
  have hderiv : ‖(classicalInhomKato hcond T U₀ f).spatialDeriv‖ ≤ Real.sqrt C₂ * (A + B) :=
    le_of_sq_le_sq hderiv_sq (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  rw [KatoSpace.norm_def, inhomKatoConst]
  change _ ≤ (2 + Real.sqrt C₂) * (A + B)
  linarith

end ClassicalInhomKato

end Papers.arxiv_2408_15705

end
