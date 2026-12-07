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

public import PaperLib.Analysis.Semigroups.Duhamel
public import Papers.arxiv_2408_15705.LinearEstimates
public import Papers.arxiv_2408_15705.NonlinearForcing

import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import PaperLib.Analysis.Sobolev.IntervalDistributionalRegularity
import PaperLib.Analysis.Sobolev.IntervalSobolevLifts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Inhomogeneous Linear Well-Posedness and Energy/Trace Estimates (`Theorem th:KatoSou`)

This module formalizes the dense classical forcing subspace, classical inhomogeneous solutions via
`StronglyContinuousSemigroup.duhamel`, and a priori state and boundary trace estimates for the
delayed Hirota–Satsuma system with source `(f₁, f₂) ∈ L¹(0, T; X₀)` (`arXiv:2408.15705v2`,
Section 2, Theorem `th:KatoSou` and `\eqref{eq:KatoSou}`):

1. **Dense classical forcing**: `spatialDomainSubmodule` (compactly supported smooth spatial
   pairs whose zero-delay extension lies in `hsGeneratorDomain L α β h`) and bounded continuous
   linear combinations `classicalForcingBcf` generate a dense subspace `classicalForcingSubmodule`
   of `L¹(0, T; X₀)` on which `StronglyContinuousSemigroup.duhamel` produces classical solutions
   in `hsGeneratorDomain L α β h`.
2. **Classical inhomogeneous energy and trace estimates**: along classical inhomogeneous
   solutions, energy dissipation with source (`\eqref{eq:KatoSou.1}`) yields uniform `C([0, T], H)`
   and boundary trace `L²(0, T)` bounds in terms of `‖U₀‖_H + ‖f‖_{L¹(0, T; X₀)}`.

## Main declarations

* `Papers.«arxiv-2408.15705».spatialDomainSubmodule`,
  `Papers.«arxiv-2408.15705».dense_spatialDomainSubmodule`: dense domain-compatible spatial pairs.
* `Papers.«arxiv-2408.15705».ClassicalForcing`,
  `Papers.«arxiv-2408.15705».classicalForcingSubmodule`,
  `Papers.«arxiv-2408.15705».dense_classicalForcingSubmodule`: dense classical forcing space.
* `Papers.«arxiv-2408.15705».classicalInhomCurve`,
  `Papers.«arxiv-2408.15705».totalEnergy_classicalInhomCurve_sub_le`,
  `Papers.«arxiv-2408.15705».norm_classicalInhomTraj_le`,
  `Papers.«arxiv-2408.15705».norm_sq_classicalInhomTraces_le`: classical inhomogeneous solutions
  and energy/trace estimates.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v2`):
  * Section 2, Theorem `th:KatoSou` (`main.tex:421–431`, `main.tex:436–460`): energy inequality
    with source and $C([0, T], H)$ / $L^2(0, T)$ trace bounds.

-/

public section

noncomputable section

open Distributions Filter IntervalSobolev MeasureTheory Set TauCeti TauCeti.Semigroups
  TopologicalSpace
open scoped ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2408_15705

/-! ### 1. Dense classical forcing subspace and classical inhomogeneous solutions -/

section ClassicalForcing

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]

/-- Spatial pairs `y ∈ SpatialPairL2 L` whose zero-delay extension `ofSpatialPairCLM y` belongs to
the primal generator domain `hsGeneratorDomain L α β h`. -/
def spatialDomainSubmodule : Submodule ℝ (SpatialPairL2 L) :=
  (hsGeneratorDomain L α β h).comap HirotaSatsumaState.ofSpatialPairCLM.toLinearMap

private lemma l2_inner_eq_setIntegral' {a b : ℝ}
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo a b, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma eq_zero_of_testFunction_inner_eq_zero' {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hf : ∀ φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ⟪W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ), f⟫_ℝ = 0) :
    f = 0 := by
  obtain ⟨u, hu_val, hu_grad⟩ := exists_w1p_of_testFunction_pairing hab 0 f fun φ ↦ by
    have h0 := hf φ
    rw [l2_inner_eq_setIntegral', W1p.value_ofTestFunctionₗ] at h0
    have hlhs : ∫ x in Ioo a b, (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) x *
        deriv (φ : ℝ → ℝ) x = 0 := by
      have heq : ∫ x in Ioo a b, (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) x *
          deriv (φ : ℝ → ℝ) x = ∫ _ in Ioo a b, (0 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      rw [heq, integral_zero]
    have hrhs : ∫ x in Ioo a b, f x * (φ : ℝ → ℝ) x = 0 := by
      rw [← h0]; refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [hx, mul_comm]
    rw [hlhs, hrhs, neg_zero]
  have hu0 : u = 0 := W1p.ext_value (hu_val.trans (by rw [← W1p.valueL_apply, map_zero]))
  rw [← hu_grad, hu0, ← W1p.gradientL_apply, map_zero]

private lemma testFunction_pair_mem_spatialDomainSubmodule
    (φu φv : 𝓓((⟨Ioo 0 L, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    SpatialPairL2.mkPair
      (W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 φu))
      (W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 φv)) ∈
      spatialDomainSubmodule L α β h := by
  let hL : 0 < L := Fact.out
  obtain ⟨uHat, hu_w1p0, hu0, -, -, -, huda, hudb, -, -⟩ :=
    exists_intervalH3_of_testFunction hL φu
  obtain ⟨vHat, hv_w1p0, hv0, -, -, -, -, hvdb, -, -⟩ :=
    exists_intervalH3_of_testFunction hL φv
  have hu_eq : Wkp.value 3 uHat =
      W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 φu) := by
    apply Lp.ext; rw [W1p.value_ofTestFunctionₗ]
    filter_upwards [value_ae_eq_valRepH3L hL uHat, testFunctionLp_apply_ae (mu := volume) 2 φu,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxI
    rw [hx1, projIcc_of_mem hL.le (Ioo_subset_Icc_self hxI),
      hu0 ⟨x, Ioo_subset_Icc_self hxI⟩, hx2]
  have hv_eq : Wkp.value 3 vHat =
      W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 φv) := by
    apply Lp.ext; rw [W1p.value_ofTestFunctionₗ]
    filter_upwards [value_ae_eq_valRepH3L hL vHat, testFunctionLp_apply_ae (mu := volume) 2 φv,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxI
    rw [hx1, projIcc_of_mem hL.le (Ioo_subset_Icc_self hxI),
      hv0 ⟨x, Ioo_subset_Icc_self hxI⟩, hx2]
  change HirotaSatsumaState.ofSpatialPairCLM _ ∈ hsGeneratorDomain L α β h
  rw [mem_hsGeneratorDomain_iff]
  refine ⟨uHat, vHat, 0, ?_, ?_, ?_, hu_w1p0, hv_w1p0, huda, ?_, ?_⟩
  · simp [hu_eq]
  · simp [hv_eq]
  · simp [← W1p.valueL_apply]
  · rw [map_zero, ContinuousMap.zero_apply, hudb]
  · simp only [map_zero, ContinuousMap.zero_apply, hvdb, hudb]; ring

/-- `spatialDomainSubmodule L α β h` is dense in `SpatialPairL2 L`. -/
theorem dense_spatialDomainSubmodule :
    Dense (spatialDomainSubmodule L α β h : Set (SpatialPairL2 L)) := by
  let hL : 0 < L := Fact.out
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  have hval0 : W1p.value (0 : TauCeti.W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  have hu : SpatialPairL2.fst y = 0 := eq_zero_of_testFunction_inner_eq_zero' hL _ fun φu ↦ by
    have h0 := hy _ (testFunction_pair_mem_spatialDomainSubmodule L α β h φu 0)
    rw [SpatialPairL2.inner_eq, SpatialPairL2.fst_mkPair, SpatialPairL2.snd_mkPair,
      map_zero, hval0, inner_zero_left, add_zero] at h0
    exact h0
  have hv : SpatialPairL2.snd y = 0 := eq_zero_of_testFunction_inner_eq_zero' hL _ fun φv ↦ by
    have h0 := hy _ (testFunction_pair_mem_spatialDomainSubmodule L α β h 0 φv)
    rw [SpatialPairL2.inner_eq, SpatialPairL2.fst_mkPair, SpatialPairL2.snd_mkPair,
      map_zero, hval0, inner_zero_left, zero_add] at h0
    exact h0
  ext1 <;> simp [hu, hv]

/-- Classical spatially smooth forcing functions `f : ℝ → SpatialPairL2 L` that take values in
`spatialDomainSubmodule L α β h` and remain continuous into `hsGeneratorDomain L α β h` with
uniform norm bound. -/
structure ClassicalForcing where
  /-- Underlying `L^2(0,L)^2`-valued forcing function of time. -/
  toFun : ℝ → SpatialPairL2 L
  continuous_toFun : Continuous toFun
  mem_domain : ∀ s : ℝ, HirotaSatsumaState.ofSpatialPairCLM (toFun s) ∈ hsGeneratorDomain L α β h
  continuous_generator : Continuous fun s : ℝ ↦
    hsGenerator L α β h ⟨HirotaSatsumaState.ofSpatialPairCLM (toFun s), mem_domain s⟩
  bounded : ∃ B : ℝ, ∀ s : ℝ, ‖toFun s‖ ≤ B

/-- Zero classical forcing function. -/
def classicalForcingZero : ClassicalForcing L α β h where
  toFun := fun _ ↦ 0
  continuous_toFun := continuous_const
  mem_domain := fun _ ↦ by rw [map_zero]; exact (hsGeneratorDomain L α β h).zero_mem
  continuous_generator := by
    have h0 : (fun _ : ℝ ↦ hsGenerator L α β h
        ⟨HirotaSatsumaState.ofSpatialPairCLM (0 : SpatialPairL2 L),
          by rw [map_zero]; exact (hsGeneratorDomain L α β h).zero_mem⟩) = fun _ ↦ 0 := by
      ext1 s
      exact (congr_arg (hsGenerator L α β h) (Subtype.ext (map_zero _))).trans
        (hsGenerator L α β h).toFun.map_zero
    exact h0 ▸ continuous_const
  bounded := ⟨0, fun _ ↦ by simp⟩

/-- Pointwise sum of two classical forcing functions. -/
def classicalForcingAdd (f g : ClassicalForcing L α β h) : ClassicalForcing L α β h where
  toFun := fun s ↦ f.toFun s + g.toFun s
  continuous_toFun := f.continuous_toFun.add g.continuous_toFun
  mem_domain := fun s ↦ by
    rw [map_add]; exact (hsGeneratorDomain L α β h).add_mem (f.mem_domain s) (g.mem_domain s)
  continuous_generator := by
    have hmem (s : ℝ) :
        HirotaSatsumaState.ofSpatialPairCLM (f.toFun s + g.toFun s) ∈
          hsGeneratorDomain L α β h := by
      rw [map_add]
      exact (hsGeneratorDomain L α β h).add_mem (f.mem_domain s) (g.mem_domain s)
    have hadd : (fun s : ℝ ↦ hsGenerator L α β h
        ⟨HirotaSatsumaState.ofSpatialPairCLM (f.toFun s + g.toFun s), hmem s⟩) =
        fun s : ℝ ↦
          hsGenerator L α β h ⟨HirotaSatsumaState.ofSpatialPairCLM (f.toFun s), f.mem_domain s⟩ +
          hsGenerator L α β h
            ⟨HirotaSatsumaState.ofSpatialPairCLM (g.toFun s), g.mem_domain s⟩ := by
      ext1 s
      exact (congr_arg (hsGenerator L α β h)
        (Subtype.ext
          (map_add HirotaSatsumaState.ofSpatialPairCLM (f.toFun s) (g.toFun s)))).trans
        ((hsGenerator L α β h).toFun.map_add _ _)
    exact hadd ▸ (f.continuous_generator.add g.continuous_generator)
  bounded := by
    obtain ⟨Bf, hBf⟩ := f.bounded; obtain ⟨Bg, hBg⟩ := g.bounded
    exact ⟨Bf + Bg, fun s ↦ (norm_add_le _ _).trans (add_le_add (hBf s) (hBg s))⟩

/-- Scalar multiple of a classical forcing function. -/
def classicalForcingSmul (c : ℝ) (f : ClassicalForcing L α β h) :
    ClassicalForcing L α β h where
  toFun := fun s ↦ c • f.toFun s
  continuous_toFun := f.continuous_toFun.const_smul c
  mem_domain := fun s ↦ by
    rw [map_smul]; exact (hsGeneratorDomain L α β h).smul_mem c (f.mem_domain s)
  continuous_generator := by
    have hsm : (fun s : ℝ ↦ hsGenerator L α β h
        ⟨HirotaSatsumaState.ofSpatialPairCLM (c • f.toFun s),
          (by rw [map_smul]; exact (hsGeneratorDomain L α β h).smul_mem c (f.mem_domain s))⟩) =
        fun s : ℝ ↦
          c • hsGenerator L α β h
            ⟨HirotaSatsumaState.ofSpatialPairCLM (f.toFun s), f.mem_domain s⟩ := by
      ext1 s
      exact (congr_arg (hsGenerator L α β h)
        (Subtype.ext (map_smul HirotaSatsumaState.ofSpatialPairCLM c (f.toFun s)))).trans
        ((hsGenerator L α β h).toFun.map_smul _ _)
    exact hsm ▸ (f.continuous_generator.const_smul c)
  bounded := by
    obtain ⟨Bf, hBf⟩ := f.bounded
    refine ⟨|c| * Bf, fun s ↦ ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hBf s) (abs_nonneg c)

private def classicalForcingBcf (φ : BoundedContinuousFunction ℝ ℝ)
    (y : spatialDomainSubmodule L α β h) : ClassicalForcing L α β h where
  toFun := fun s ↦ φ s • (y : SpatialPairL2 L)
  continuous_toFun := φ.continuous.smul continuous_const
  mem_domain := fun s ↦ by
    rw [map_smul]; exact (hsGeneratorDomain L α β h).smul_mem (φ s) y.2
  continuous_generator := by
    have hsm : (fun s : ℝ ↦ hsGenerator L α β h
        ⟨HirotaSatsumaState.ofSpatialPairCLM (φ s • (y : SpatialPairL2 L)),
          (by rw [map_smul]; exact (hsGeneratorDomain L α β h).smul_mem (φ s) y.2)⟩) =
        fun s : ℝ ↦
          φ s • hsGenerator L α β h
            ⟨HirotaSatsumaState.ofSpatialPairCLM (y : SpatialPairL2 L), y.2⟩ := by
      ext1 s
      exact (congr_arg (hsGenerator L α β h)
        (Subtype.ext
          (map_smul HirotaSatsumaState.ofSpatialPairCLM (φ s) (y : SpatialPairL2 L)))).trans
        ((hsGenerator L α β h).toFun.map_smul _ _)
    exact hsm ▸ (φ.continuous.smul continuous_const)
  bounded := ⟨‖φ‖ * ‖(y : SpatialPairL2 L)‖, fun s ↦ by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm s) (norm_nonneg _)⟩

lemma memLp_classicalForcing (T : ℝ) (f : ClassicalForcing L α β h) :
    MemLp f.toFun 1 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨B, hB⟩ := f.bounded
  exact MemLp.of_bound f.continuous_toFun.aestronglyMeasurable B (Eventually.of_forall hB)

/-- Embed a classical forcing function into `L¹((0, T); L²(0, L)²)`. -/
def classicalForcingToLp (T : ℝ) (f : ClassicalForcing L α β h) :
    Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) :=
  (memLp_classicalForcing L α β h T f).toLp f.toFun

/-- Submodule of `L¹((0, T); L²(0, L)²)` spanned by classical forcing functions. -/
def classicalForcingSubmodule (T : ℝ) :
    Submodule ℝ (Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) where
  carrier := Set.range (classicalForcingToLp L α β h T)
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨classicalForcingAdd L α β h f g, Lp.ext ?_⟩
    filter_upwards [(memLp_classicalForcing L α β h T (classicalForcingAdd L α β h f g)).coeFn_toLp,
      (memLp_classicalForcing L α β h T f).coeFn_toLp,
      (memLp_classicalForcing L α β h T g).coeFn_toLp,
      Lp.coeFn_add (classicalForcingToLp L α β h T f) (classicalForcingToLp L α β h T g)] with
      t hfg hf hg hadd
    dsimp only [classicalForcingToLp] at hfg hadd ⊢
    rw [hfg, hadd]; simp only [Pi.add_apply, hf, hg]; rfl
  zero_mem' := ⟨classicalForcingZero L α β h, Lp.ext <| by
    filter_upwards [(memLp_classicalForcing L α β h T (classicalForcingZero L α β h)).coeFn_toLp,
      Lp.coeFn_zero (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))] with t h0 hz
    dsimp only [classicalForcingToLp] at h0 ⊢
    rw [h0, hz]; rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    refine ⟨classicalForcingSmul L α β h c f, Lp.ext ?_⟩
    filter_upwards
      [(memLp_classicalForcing L α β h T (classicalForcingSmul L α β h c f)).coeFn_toLp,
      (memLp_classicalForcing L α β h T f).coeFn_toLp,
      Lp.coeFn_smul c (classicalForcingToLp L α β h T f)] with t hcf hf hsm
    dsimp only [classicalForcingToLp] at hcf hsm ⊢
    rw [hcf, hsm]; simp only [Pi.smul_apply, hf]; rfl

lemma dense_classicalForcingSubmodule (T : ℝ) :
    Dense (classicalForcingSubmodule L α β h T :
      Set (Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))) := by
  let μ := volume.restrict (Ioo 0 T)
  let D := classicalForcingSubmodule L α β h T
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro g _
  have hg_mem : g ∈ closure ((ℝ →₁ₛ[μ] SpatialPairL2 L : Set (Lp (SpatialPairL2 L) 1 μ))) :=
    Lp.simpleFunc.dense ENNReal.one_ne_top g
  refine isClosed_closure.closure_subset_iff.mpr ?_ hg_mem
  rintro a ha
  refine Lp.simpleFunc.induction one_ne_zero ENNReal.one_ne_top
    (P := fun f : ℝ →₁ₛ[μ] SpatialPairL2 L ↦ (f : Lp (SpatialPairL2 L) 1 μ) ∈ D.topologicalClosure)
    ?_ (fun _ _ _ _ _ h1 h2 ↦ D.topologicalClosure.add_mem h1 h2) ⟨a, ha⟩
  intro c E hE hEμ
  have hind_cont : Continuous
      (indicatorConstLp 1 hE hEμ.ne : SpatialPairL2 L → Lp (SpatialPairL2 L) 1 μ) := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_id : Tendsto id (𝓝 y) (𝓝 y))).const_mul
          (μ E).toReal))
      (fun _ ↦ norm_nonneg _) fun z ↦ ?_
    rw [indicatorConstLp_sub, id_eq]
    exact norm_indicatorConstLp_le.trans (by simp [Measure.real, mul_comm])
  have hclosed_y : IsClosed { y : SpatialPairL2 L |
      indicatorConstLp 1 hE hEμ.ne y ∈ D.topologicalClosure } :=
    isClosed_closure.preimage hind_cont
  refine hclosed_y.closure_subset_iff.mpr ?_ (dense_spatialDomainSubmodule L α β h c)
  intro y hy
  let smulMap : ℝ →L[ℝ] SpatialPairL2 L :=
    ((LinearMap.lsmul ℝ (SpatialPairL2 L)).flip y).toContinuousLinearMap
  let smulY : Lp ℝ 1 μ →L[ℝ] Lp (SpatialPairL2 L) 1 μ := smulMap.compLpL 1 μ
  have h1 : smulY (indicatorConstLp 1 hE hEμ.ne (1 : ℝ)) ∈ D.topologicalClosure := by
    refine (BoundedContinuousFunction.toLp_denseRange (α := ℝ) (E := ℝ) (𝕜 := ℝ) (μ := μ)
      ENNReal.one_ne_top).induction_on (indicatorConstLp 1 hE hEμ.ne (1 : ℝ))
      (isClosed_closure.preimage smulY.continuous) fun φ ↦ subset_closure ?_
    refine ⟨classicalForcingBcf L α β h φ ⟨y, hy⟩, Lp.ext ?_⟩
    filter_upwards
      [(memLp_classicalForcing L α β h T (classicalForcingBcf L α β h φ ⟨y, hy⟩)).coeFn_toLp,
      smulMap.coeFn_compLpL (p := 1) (μ := μ) (BoundedContinuousFunction.toLp 1 μ ℝ φ),
      BoundedContinuousFunction.coeFn_toLp (p := 1) (μ := μ) (𝕜 := ℝ) φ] with t hcf hsm hφ
    dsimp only [classicalForcingToLp, smulY]
    rw [hcf, hsm, hφ]; rfl
  have heq : smulY (indicatorConstLp 1 hE hEμ.ne (1 : ℝ)) =
      indicatorConstLp 1 hE hEμ.ne y := by
    apply Lp.ext
    filter_upwards [smulMap.coeFn_compLpL (p := 1) (μ := μ) (indicatorConstLp 1 hE hEμ.ne (1 : ℝ)),
      indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hE) (hμs := hEμ.ne) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hE) (hμs := hEμ.ne) (c := y)] with
      t hsm h1t hyt
    dsimp only [smulY]
    rw [hsm, h1t, hyt]
    by_cases ht : t ∈ E <;> simp [ht, smulMap]
  rwa [heq] at h1

end ClassicalForcing

/-! ### 2. Classical inhomogeneous solutions and a priori estimates -/

section ClassicalInhomEstimates

variable {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

/-- Classical Duhamel solution curve for the inhomogeneous linear Hirota-Satsuma Cauchy problem. -/
def classicalInhomCurve
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) :
    HirotaSatsumaState L β h :=
  ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.duhamel
    (fun s ↦ HirotaSatsumaState.ofSpatialPairCLM (f.toFun s))
    (U₀ : HirotaSatsumaState L β h)) t

lemma isInhomogeneousClassicalSolution_classicalInhomCurve
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    IsInhomogeneousClassicalSolution
      (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.generator
      (fun s ↦ HirotaSatsumaState.ofSpatialPairCLM (f.toFun s))
      (U₀ : HirotaSatsumaState L β h)
      (classicalInhomCurve hcond U₀ f) := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  refine S.isInhomogeneousClassicalSolution_duhamel
    ((hsSemigroup_domain L α β h hcond).symm ▸ U₀.2)
    (HirotaSatsumaState.ofSpatialPairCLM.continuous.comp f.continuous_toFun).continuousOn ?_
  refine ⟨fun s ↦ hsGenerator L α β h
    ⟨HirotaSatsumaState.ofSpatialPairCLM (f.toFun s), f.mem_domain s⟩,
    f.continuous_generator.continuousOn, fun s _ ↦ ?_⟩
  refine ⟨(hsSemigroup_domain L α β h hcond).symm ▸ f.mem_domain s, ?_⟩
  exact LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond) _ (f.mem_domain s)

lemma classicalInhomCurve_zero
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    classicalInhomCurve hcond U₀ f 0 = (U₀ : HirotaSatsumaState L β h) :=
  (isInhomogeneousClassicalSolution_classicalInhomCurve hcond U₀ f).apply_zero

lemma classicalInhomCurve_mem_domain
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) {t : ℝ} (ht : 0 ≤ t) :
    classicalInhomCurve hcond U₀ f t ∈ hsGeneratorDomain L α β h := by
  have hmem := (isInhomogeneousClassicalSolution_classicalInhomCurve hcond U₀ f).mem_domain ht
  rw [(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.generator_domain,
    hsSemigroup_domain] at hmem
  exact hmem

lemma hasDerivAt_classicalInhomCurve
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (classicalInhomCurve hcond U₀ f)
      (hsGenerator L α β h
        ⟨classicalInhomCurve hcond U₀ f t, classicalInhomCurve_mem_domain hcond U₀ f ht.le⟩ +
        HirotaSatsumaState.ofSpatialPairCLM (f.toFun t)) t := by
  have hsol := isInhomogeneousClassicalSolution_classicalInhomCurve hcond U₀ f
  have hder := hsol.hasDerivWithinAt ht.le
  have hgen : (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.generator
      ⟨classicalInhomCurve hcond U₀ f t, hsol.mem_domain ht.le⟩ =
      hsGenerator L α β h
        ⟨classicalInhomCurve hcond U₀ f t, classicalInhomCurve_mem_domain hcond U₀ f ht.le⟩ :=
    LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond) (hsol.mem_domain ht.le)
      (classicalInhomCurve_mem_domain hcond U₀ f ht.le)
  rw [hgen] at hder
  exact hder.hasDerivAt (Ici_mem_nhds ht)

lemma continuousOn_classicalInhomCurve
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ContinuousOn (classicalInhomCurve hcond U₀ f) (Ici 0) :=
  (isInhomogeneousClassicalSolution_classicalInhomCurve hcond U₀ f).continuousOn

private def classicalInhomGenVal
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) :
    HirotaSatsumaState L β h :=
  if ht : 0 ≤ t then
    hsGenerator L α β h
      ⟨classicalInhomCurve hcond U₀ f t, classicalInhomCurve_mem_domain hcond U₀ f ht⟩
  else 0

private lemma classicalInhomGenVal_of_nonneg
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) {t : ℝ} (ht : 0 ≤ t) :
    classicalInhomGenVal hcond U₀ f t =
      hsGenerator L α β h
        ⟨classicalInhomCurve hcond U₀ f t, classicalInhomCurve_mem_domain hcond U₀ f ht⟩ := by
  unfold classicalInhomGenVal; simp only [ht, ↓reduceDIte]

private lemma continuousOn_classicalInhomGenVal
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ContinuousOn (classicalInhomGenVal hcond U₀ f) (Ici 0) := by
  have hsol := isInhomogeneousClassicalSolution_classicalInhomCurve hcond U₀ f
  have hsol' := (@isInhomogeneousClassicalSolution_def (HirotaSatsumaState L β h) _ _
    (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.generator
    (fun s ↦ HirotaSatsumaState.ofSpatialPairCLM (f.toFun s))
    (U₀ : HirotaSatsumaState L β h)
    (classicalInhomCurve hcond U₀ f)).mp hsol
  obtain ⟨-, w', hw'_cont, hderiv⟩ := hsol'
  have hF_cont : ContinuousOn
      (fun s ↦ (HirotaSatsumaState.ofSpatialPairCLM (f.toFun s) : HirotaSatsumaState L β h))
      (Ici 0) :=
    (HirotaSatsumaState.ofSpatialPairCLM.continuous.comp f.continuous_toFun).continuousOn
  refine (hw'_cont.sub hF_cont).congr fun t (ht : 0 ≤ t) ↦ ?_
  obtain ⟨hdom, -, heq⟩ := hderiv t ht
  have hgen : (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.generator
      ⟨classicalInhomCurve hcond U₀ f t, hdom⟩ =
      hsGenerator L α β h
        ⟨classicalInhomCurve hcond U₀ f t, classicalInhomCurve_mem_domain hcond U₀ f ht⟩ :=
    LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond) hdom
      (classicalInhomCurve_mem_domain hcond U₀ f ht)
  rw [classicalInhomGenVal_of_nonneg hcond U₀ f ht, Pi.sub_apply, heq, hgen, add_sub_cancel_right]

private lemma continuousOn_of_norm_bound_Ici {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (lift : ℝ → E) (f₁ f₂ : ℝ → F) (C D : ℝ)
    (hf₁ : ContinuousOn f₁ (Ici 0)) (hf₂ : ContinuousOn f₂ (Ici 0))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ),
      ‖lift s - lift t‖ ≤ C * (‖f₁ s - f₁ t‖ + D * ‖f₂ s - f₂ t‖)) :
    ContinuousOn lift (Ici 0) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht1 := tendsto_iff_norm_sub_tendsto_zero.mp (hf₁ t ht)
  have ht2 := tendsto_iff_norm_sub_tendsto_zero.mp (hf₂ t ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero, add_zero] using (ht1.add (ht2.const_mul D)).const_mul C)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hbound t ht s hs

/-- `H³(0, L)` lift of the `u`-component of `classicalInhomCurve` for `t ≥ 0`. -/
def classicalInhomLiftU
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) :
    IntervalH3 0 L :=
  if ht : 0 ≤ t then hsLiftU (classicalInhomCurve_mem_domain hcond U₀ f ht) else 0

/-- `H³(0, L)` lift of the `v`-component of `classicalInhomCurve` for `t ≥ 0`. -/
def classicalInhomLiftV
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) :
    IntervalH3 0 L :=
  if ht : 0 ≤ t then hsLiftV (classicalInhomCurve_mem_domain hcond U₀ f ht) else 0

/-- `H¹(0, 1)` lift of the delay component `z` of `classicalInhomCurve` for `t ≥ 0`. -/
def classicalInhomLiftZ
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) :
    TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  if ht : 0 ≤ t then hsLiftZ (classicalInhomCurve_mem_domain hcond U₀ f ht) else 0

lemma classicalInhomLiftU_of_nonneg
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) {t : ℝ} (ht : 0 ≤ t) :
    classicalInhomLiftU hcond U₀ f t = hsLiftU (classicalInhomCurve_mem_domain hcond U₀ f ht) := by
  unfold classicalInhomLiftU; simp only [ht, ↓reduceDIte]

lemma classicalInhomLiftV_of_nonneg
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) {t : ℝ} (ht : 0 ≤ t) :
    classicalInhomLiftV hcond U₀ f t = hsLiftV (classicalInhomCurve_mem_domain hcond U₀ f ht) := by
  unfold classicalInhomLiftV; simp only [ht, ↓reduceDIte]

lemma classicalInhomLiftZ_of_nonneg
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) {t : ℝ} (ht : 0 ≤ t) :
    classicalInhomLiftZ hcond U₀ f t = hsLiftZ (classicalInhomCurve_mem_domain hcond U₀ f ht) := by
  unfold classicalInhomLiftZ; simp only [ht, ↓reduceDIte]

lemma continuousOn_classicalInhomLiftU
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ContinuousOn (classicalInhomLiftU hcond U₀ f) (Ici 0) := by
  let U := classicalInhomCurve hcond U₀ f
  let V := classicalInhomGenVal hcond U₀ f
  have hu_cont : ContinuousOn (fun t ↦ (U t).u) (Ici 0) := by
    simpa only [Function.comp_def, HirotaSatsumaState.uCLM_apply] using
      HirotaSatsumaState.uCLM.continuous.comp_continuousOn
        (continuousOn_classicalInhomCurve hcond U₀ f)
  have hvu_cont : ContinuousOn (fun t ↦ (V t).u) (Ici 0) := by
    simpa only [Function.comp_def, HirotaSatsumaState.uCLM_apply] using
      HirotaSatsumaState.uCLM.continuous.comp_continuousOn
        (continuousOn_classicalInhomGenVal hcond U₀ f)
  obtain ⟨C, -, hCbound⟩ := exists_norm_intervalH3_le_add_norm_thirdDerivLpL (Fact.out : 0 < L)
  refine continuousOn_of_norm_bound_Ici (classicalInhomLiftU hcond U₀ f)
    (fun t ↦ (U t).u) (fun t ↦ (V t).u) C 2 hu_cont hvu_cont fun t ht s hs ↦ ?_
  have hd3 : ∀ r (hr : 0 ≤ r), thirdDerivLpL 0 L (classicalInhomLiftU hcond U₀ f r) =
      (2 : ℝ) • (V r).u := fun r hr ↦ by
    dsimp only [V]
    have h1 : (1 / 2 : ℝ) • thirdDerivLpL 0 L
        (hsLiftU (classicalInhomCurve_mem_domain hcond U₀ f hr)) =
        (classicalInhomGenVal hcond U₀ f r).u := by
      rw [classicalInhomGenVal_of_nonneg hcond U₀ f hr, hsGenerator_u]
    rw [classicalInhomLiftU_of_nonneg hcond U₀ f hr, ← h1, smul_smul]; norm_num
  have hb := hCbound (classicalInhomLiftU hcond U₀ f s - classicalInhomLiftU hcond U₀ f t)
  rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply, map_sub,
    hd3 s hs, hd3 t ht, classicalInhomLiftU_of_nonneg hcond U₀ f hs,
    classicalInhomLiftU_of_nonneg hcond U₀ f ht, value_hsLiftU, value_hsLiftU,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)] at hb
  rw [classicalInhomLiftU_of_nonneg hcond U₀ f hs, classicalInhomLiftU_of_nonneg hcond U₀ f ht]
  exact hb

lemma continuousOn_classicalInhomLiftV
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ContinuousOn (classicalInhomLiftV hcond U₀ f) (Ici 0) := by
  let U := classicalInhomCurve hcond U₀ f
  let V := classicalInhomGenVal hcond U₀ f
  have hv_cont : ContinuousOn (fun t ↦ (U t).v) (Ici 0) := by
    simpa only [Function.comp_def, HirotaSatsumaState.vCLM_apply] using
      HirotaSatsumaState.vCLM.continuous.comp_continuousOn
        (continuousOn_classicalInhomCurve hcond U₀ f)
  have hvv_cont : ContinuousOn (fun t ↦ (V t).v) (Ici 0) := by
    simpa only [Function.comp_def, HirotaSatsumaState.vCLM_apply] using
      HirotaSatsumaState.vCLM.continuous.comp_continuousOn
        (continuousOn_classicalInhomGenVal hcond U₀ f)
  obtain ⟨C, -, hCbound⟩ := exists_norm_intervalH3_le_add_norm_thirdDerivLpL (Fact.out : 0 < L)
  refine continuousOn_of_norm_bound_Ici (classicalInhomLiftV hcond U₀ f)
    (fun t ↦ (U t).v) (fun t ↦ (V t).v) C 1 hv_cont hvv_cont fun t ht s hs ↦ ?_
  have hd3 : ∀ r (hr : 0 ≤ r), thirdDerivLpL 0 L (classicalInhomLiftV hcond U₀ f r) =
      -((V r).v) := fun r hr ↦ by
    dsimp only [V]
    have h1 : -(thirdDerivLpL 0 L (hsLiftV (classicalInhomCurve_mem_domain hcond U₀ f hr))) =
        (classicalInhomGenVal hcond U₀ f r).v := by
      rw [classicalInhomGenVal_of_nonneg hcond U₀ f hr, hsGenerator_v]
    rw [classicalInhomLiftV_of_nonneg hcond U₀ f hr, ← h1, neg_neg]
  have hb := hCbound (classicalInhomLiftV hcond U₀ f s - classicalInhomLiftV hcond U₀ f t)
  rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply, map_sub,
    hd3 s hs, hd3 t ht, classicalInhomLiftV_of_nonneg hcond U₀ f hs,
    classicalInhomLiftV_of_nonneg hcond U₀ f ht, value_hsLiftV, value_hsLiftV,
    neg_sub_neg, norm_sub_rev ((V t).v) ((V s).v)] at hb
  rw [classicalInhomLiftV_of_nonneg hcond U₀ f hs, classicalInhomLiftV_of_nonneg hcond U₀ f ht]
  simpa only [one_mul] using hb

lemma continuousOn_classicalInhomLiftZ
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ContinuousOn (classicalInhomLiftZ hcond U₀ f) (Ici 0) := by
  have hh0 : h ≠ 0 := (Fact.out : 0 < h).ne'
  let U := classicalInhomCurve hcond U₀ f
  let V := classicalInhomGenVal hcond U₀ f
  have hz_cont : ContinuousOn (fun t ↦ (U t).z) (Ici 0) := by
    simpa only [Function.comp_def, HirotaSatsumaState.zCLM_apply] using
      HirotaSatsumaState.zCLM.continuous.comp_continuousOn
        (continuousOn_classicalInhomCurve hcond U₀ f)
  have hvz_cont : ContinuousOn (fun t ↦ (V t).z) (Ici 0) := by
    simpa only [Function.comp_def, HirotaSatsumaState.zCLM_apply] using
      HirotaSatsumaState.zCLM.continuous.comp_continuousOn
        (continuousOn_classicalInhomGenVal hcond U₀ f)
  refine continuousOn_of_norm_bound_Ici (classicalInhomLiftZ hcond U₀ f)
    (fun t ↦ (U t).z) (fun t ↦ (V t).z) 1 h hz_cont hvz_cont fun t ht s hs ↦ ?_
  have hg : ∀ r (hr : 0 ≤ r), W1p.gradient (classicalInhomLiftZ hcond U₀ f r) =
      (-h) • (V r).z := fun r hr ↦ by
    dsimp only [V]
    have h1 : -(1 / h) • W1p.gradient (hsLiftZ (classicalInhomCurve_mem_domain hcond U₀ f hr)) =
        (classicalInhomGenVal hcond U₀ f r).z := by
      rw [classicalInhomGenVal_of_nonneg hcond U₀ f hr, hsGenerator_z]
    rw [classicalInhomLiftZ_of_nonneg hcond U₀ f hr, ← h1, smul_smul,
      show -h * -(1 / h) = 1 by field_simp [hh0], one_smul]
  have hb := W1p.norm_le_norm_value_add_norm_gradient
    (classicalInhomLiftZ hcond U₀ f s - classicalInhomLiftZ hcond U₀ f t)
  rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply,
    W1p.gradient_sub, hg s hs, hg t ht, classicalInhomLiftZ_of_nonneg hcond U₀ f hs,
    classicalInhomLiftZ_of_nonneg hcond U₀ f ht, value_hsLiftZ, value_hsLiftZ,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Fact.out : 0 < h)] at hb
  rw [classicalInhomLiftZ_of_nonneg hcond U₀ f hs, classicalInhomLiftZ_of_nonneg hcond U₀ f ht]
  simpa only [one_mul] using hb

/-- Classical right spatial trace `u_x(t, L)` along `classicalInhomCurve`. -/
def classicalInhomUxL
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) : ℝ :=
  derivRepH3L (Fact.out : 0 < L) (classicalInhomLiftU hcond U₀ f t)
    ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩

/-- Classical right delay trace `z(t, 1)` along `classicalInhomCurve`. -/
def classicalInhomZ1
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) : ℝ :=
  W1p.intervalRepresentativeL zero_lt_one (classicalInhomLiftZ hcond U₀ f t)
    ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- Classical left spatial trace `v_x(t, 0)` along `classicalInhomCurve`. -/
def classicalInhomVx0
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) : ℝ :=
  derivRepH3L (Fact.out : 0 < L) (classicalInhomLiftV hcond U₀ f t)
    ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩

lemma classicalInhomUxL_def
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) :
    classicalInhomUxL hcond U₀ f t =
      derivRepH3L (Fact.out : 0 < L) (classicalInhomLiftU hcond U₀ f t)
        ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ := by
  unfold classicalInhomUxL; rfl

lemma classicalInhomZ1_def
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) :
    classicalInhomZ1 hcond U₀ f t =
      W1p.intervalRepresentativeL zero_lt_one (classicalInhomLiftZ hcond U₀ f t)
        ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
  unfold classicalInhomZ1; rfl

lemma classicalInhomVx0_def
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : ℝ) :
    classicalInhomVx0 hcond U₀ f t =
      derivRepH3L (Fact.out : 0 < L) (classicalInhomLiftV hcond U₀ f t)
        ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩ := by
  unfold classicalInhomVx0; rfl

lemma continuousOn_classicalInhomUxL
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ContinuousOn (classicalInhomUxL hcond U₀ f) (Ici 0) := by
  intro t ht
  exact ((ContinuousMap.evalCLM ℝ ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩).continuous.comp
    (derivRepH3L (Fact.out : 0 < L)).continuous).continuousAt.comp_continuousWithinAt
    (continuousOn_classicalInhomLiftU hcond U₀ f t ht)

lemma continuousOn_classicalInhomZ1
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ContinuousOn (classicalInhomZ1 hcond U₀ f) (Ici 0) := by
  intro t ht
  exact ((ContinuousMap.evalCLM ℝ ⟨1, right_mem_Icc.2 zero_le_one⟩).continuous.comp
    (W1p.intervalRepresentativeL zero_lt_one).continuous).continuousAt.comp_continuousWithinAt
    (continuousOn_classicalInhomLiftZ hcond U₀ f t ht)

lemma continuousOn_classicalInhomVx0
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ContinuousOn (classicalInhomVx0 hcond U₀ f) (Ici 0) := by
  intro t ht
  exact ((ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩).continuous.comp
    (derivRepH3L (Fact.out : 0 < L)).continuous).continuousAt.comp_continuousWithinAt
    (continuousOn_classicalInhomLiftV hcond U₀ f t ht)

omit [Fact (0 < L)] in
private lemma inner_ofSpatialPairCLM_eq (y : SpatialPairL2 L) (U : HirotaSatsumaState L β h) :
    ⟪HirotaSatsumaState.ofSpatialPairCLM y, U⟫_ℝ = ⟪y, HirotaSatsumaState.spatialPairCLM U⟫_ℝ := by
  rw [HirotaSatsumaState.inner_def, HirotaSatsumaState.spatialPairCLM_apply,
    SpatialPairL2.inner_eq]
  simp [HirotaSatsumaState.u_ofSpatialPairCLM, HirotaSatsumaState.v_ofSpatialPairCLM]

lemma totalEnergy_classicalInhomCurve_sub_le
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HirotaSatsumaState.totalEnergy (classicalInhomCurve hcond U₀ f t) +
      dissipationConst α β * ∫ r in Ioo s t,
        ((classicalInhomUxL hcond U₀ f r) ^ 2 +
          (classicalInhomZ1 hcond U₀ f r) ^ 2 +
          (classicalInhomVx0 hcond U₀ f r) ^ 2) ≤
      HirotaSatsumaState.totalEnergy (classicalInhomCurve hcond U₀ f s) +
        ∫ r in Ioo s t, ⟪f.toFun r, HirotaSatsumaState.spatialPairCLM
          (classicalInhomCurve hcond U₀ f r)⟫_ℝ := by
  let hβ : 0 < β := Fact.out
  let U := classicalInhomCurve hcond U₀ f
  let F' : ℝ → ℝ := fun r ↦
    ⟪classicalInhomGenVal hcond U₀ f r, U r⟫_ℝ +
      ⟪f.toFun r, HirotaSatsumaState.spatialPairCLM (U r)⟫_ℝ
  have hsub : Icc s t ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hs)
  have hU : ContinuousOn U (Icc s t) := (continuousOn_classicalInhomCurve hcond U₀ f).mono hsub
  have h2_cont : ContinuousOn
      (fun r ↦ ⟪f.toFun r, HirotaSatsumaState.spatialPairCLM (U r)⟫_ℝ) (Icc s t) :=
    f.continuous_toFun.continuousOn.inner
      (HirotaSatsumaState.spatialPairCLM.continuous.comp_continuousOn hU)
  have hE_cont : ContinuousOn (fun r ↦ HirotaSatsumaState.totalEnergy (U r)) (Icc s t) := by
    refine ContinuousOn.congr (f := fun r ↦ (1 / 2 : ℝ) * ⟪U r, U r⟫_ℝ)
      (continuous_const.continuousOn.mul (hU.inner hU)) fun r _ ↦ ?_
    dsimp only
    rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq, real_inner_self_eq_norm_sq]
  have hF'_cont : ContinuousOn F' (Icc s t) :=
    (((continuousOn_classicalInhomGenVal hcond U₀ f).mono hsub).inner hU).add h2_cont
  have hE_der : ∀ r ∈ Ioo s t,
      HasDerivAt (fun τ ↦ HirotaSatsumaState.totalEnergy (U τ)) (F' r) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt hs hr.1
    have hd := ((hasDerivAt_classicalInhomCurve hcond U₀ f hr0).inner ℝ
      (hasDerivAt_classicalInhomCurve hcond U₀ f hr0)).const_mul (1 / 2 : ℝ)
    have hfn : (fun τ ↦ (1 / 2 : ℝ) * ⟪U τ, U τ⟫_ℝ) =
        fun τ ↦ HirotaSatsumaState.totalEnergy (U τ) :=
      funext fun τ ↦ by
        rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq, real_inner_self_eq_norm_sq]
    rw [hfn] at hd
    have hF'_eq : (1 / 2 : ℝ) * (⟪classicalInhomCurve hcond U₀ f r,
        hsGenerator L α β h
          ⟨classicalInhomCurve hcond U₀ f r, classicalInhomCurve_mem_domain hcond U₀ f hr0.le⟩ +
          HirotaSatsumaState.ofSpatialPairCLM (f.toFun r)⟫_ℝ +
        ⟪hsGenerator L α β h
          ⟨classicalInhomCurve hcond U₀ f r, classicalInhomCurve_mem_domain hcond U₀ f hr0.le⟩ +
          HirotaSatsumaState.ofSpatialPairCLM (f.toFun r),
          classicalInhomCurve hcond U₀ f r⟫_ℝ) = F' r := by
      dsimp only [F', U]
      have hcomm : ⟪classicalInhomCurve hcond U₀ f r,
          hsGenerator L α β h
            ⟨classicalInhomCurve hcond U₀ f r, classicalInhomCurve_mem_domain hcond U₀ f hr0.le⟩ +
            HirotaSatsumaState.ofSpatialPairCLM (f.toFun r)⟫_ℝ =
          ⟪hsGenerator L α β h
            ⟨classicalInhomCurve hcond U₀ f r, classicalInhomCurve_mem_domain hcond U₀ f hr0.le⟩ +
            HirotaSatsumaState.ofSpatialPairCLM (f.toFun r),
            classicalInhomCurve hcond U₀ f r⟫_ℝ := real_inner_comm _ _
      have hadd := inner_add_left (𝕜 := ℝ)
        (hsGenerator L α β h
          ⟨classicalInhomCurve hcond U₀ f r, classicalInhomCurve_mem_domain hcond U₀ f hr0.le⟩)
        (HirotaSatsumaState.ofSpatialPairCLM (f.toFun r))
        (classicalInhomCurve hcond U₀ f r)
      rw [hcomm, ← two_mul, ← mul_assoc, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul,
        hadd, classicalInhomGenVal_of_nonneg hcond U₀ f hr0.le, inner_ofSpatialPairCLM_eq]
    exact hF'_eq ▸ hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hE_cont hE_der
    (hF'_cont.intervalIntegrable_of_Icc hst)
  rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo] at hftc
  have htr_int : IntegrableOn (fun r ↦
      -dissipationConst α β * ((classicalInhomUxL hcond U₀ f r) ^ 2 +
        (classicalInhomZ1 hcond U₀ f r) ^ 2 +
        (classicalInhomVx0 hcond U₀ f r) ^ 2)) (Ioo s t) volume := by
    have hcont_Icc : ContinuousOn (fun r ↦
        -dissipationConst α β * ((classicalInhomUxL hcond U₀ f r) ^ 2 +
          (classicalInhomZ1 hcond U₀ f r) ^ 2 +
          (classicalInhomVx0 hcond U₀ f r) ^ 2)) (Icc s t) :=
      continuous_const.continuousOn.mul
        (((((continuousOn_classicalInhomUxL hcond U₀ f).mono hsub).pow 2).add
          (((continuousOn_classicalInhomZ1 hcond U₀ f).mono hsub).pow 2)).add
          (((continuousOn_classicalInhomVx0 hcond U₀ f).mono hsub).pow 2))
    exact hcont_Icc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmono : ∫ r in Ioo s t, F' r ≤ ∫ r in Ioo s t,
      (-dissipationConst α β * ((classicalInhomUxL hcond U₀ f r) ^ 2 +
        (classicalInhomZ1 hcond U₀ f r) ^ 2 +
        (classicalInhomVx0 hcond U₀ f r) ^ 2) +
        ⟪f.toFun r, HirotaSatsumaState.spatialPairCLM (U r)⟫_ℝ) := by
    refine setIntegral_mono_on (hF'_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (htr_int.add (h2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self))
      measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 ≤ r := le_trans hs hr.1.le
    dsimp only [F', U]
    gcongr
    rw [classicalInhomGenVal_of_nonneg hcond U₀ f hr0,
      inner_hsGenerator_self_eq L α β h
        (⟨classicalInhomCurve hcond U₀ f r,
          classicalInhomCurve_mem_domain hcond U₀ f hr0⟩ : (hsGenerator L α β h).domain),
      classicalInhomUxL_def, classicalInhomZ1_def, classicalInhomVx0_def,
      classicalInhomLiftU_of_nonneg hcond U₀ f hr0,
      classicalInhomLiftV_of_nonneg hcond U₀ f hr0,
      classicalInhomLiftZ_of_nonneg hcond U₀ f hr0]
    exact half_quadForm2_boundaryMatrix_sub_le hβ hcond _ _ _
  have h2_int : IntegrableOn
      (fun r ↦ ⟪f.toFun r, HirotaSatsumaState.spatialPairCLM (U r)⟫_ℝ) (Ioo s t) volume :=
    h2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_add htr_int h2_int, MeasureTheory.integral_const_mul] at hmono
  linarith [hftc, hmono]

/-- Classical inhomogeneous trajectory restricted to `C([0, T], H)`. -/
def classicalInhomTraj (T : ℝ)
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    C(Icc 0 T, HirotaSatsumaState L β h) where
  toFun t := classicalInhomCurve hcond U₀ f t.1
  continuous_toFun :=
    (continuousOn_classicalInhomCurve hcond U₀ f).comp_continuous continuous_subtype_val
      fun t ↦ t.2.1

@[simp] theorem classicalInhomTraj_apply (T : ℝ)
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) (t : Icc 0 T) :
    classicalInhomTraj hcond T U₀ f t = classicalInhomCurve hcond U₀ f t.1 := by
  unfold classicalInhomTraj; rfl

lemma norm_classicalForcingToLp_eq_setIntegral (T : ℝ)
    (f : ClassicalForcing L α β h) :
    ‖classicalForcingToLp L α β h T f‖ = ∫ t in Ioo 0 T, ‖f.toFun t‖ := by
  rw [classicalForcingToLp, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_classicalForcing L α β h T f).coeFn_toLp] with t ht
  rw [ht]

lemma norm_classicalInhomTraj_le (T : ℝ) [Fact (0 < T)]
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ‖classicalInhomTraj hcond T U₀ f‖ ≤
      2 * (‖(U₀ : HirotaSatsumaState L β h)‖ + ‖classicalForcingToLp L α β h T f‖) := by
  let hT : 0 < T := Fact.out
  let hβ : 0 < β := Fact.out
  let hh : 0 < h := Fact.out
  let M := ‖classicalInhomTraj hcond T U₀ f‖
  let A := ‖(U₀ : HirotaSatsumaState L β h)‖
  let B := ‖classicalForcingToLp L α β h T f‖
  have hRHS_nn : 0 ≤ A ^ 2 + 2 * B * M := by positivity
  have hM_le_sqrt : M ≤ Real.sqrt (A ^ 2 + 2 * B * M) := by
    refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).2 fun t ↦ ?_
    have hsq : ‖classicalInhomCurve hcond U₀ f t.1‖ ^ 2 ≤ A ^ 2 + 2 * B * M := by
      have hen := totalEnergy_classicalInhomCurve_sub_le hcond U₀ f le_rfl t.2.1
      rw [classicalInhomCurve_zero, HirotaSatsumaState.totalEnergy_eq_half_norm_sq,
        HirotaSatsumaState.totalEnergy_eq_half_norm_sq] at hen
      have hdiss_nn : 0 ≤ dissipationConst α β * ∫ r in Ioo 0 t.1,
          ((classicalInhomUxL hcond U₀ f r) ^ 2 +
            (classicalInhomZ1 hcond U₀ f r) ^ 2 +
            (classicalInhomVx0 hcond U₀ f r) ^ 2) :=
        mul_nonneg (dissipationConst_pos hβ hcond).le
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
      have hsrc_le : ∫ r in Ioo 0 t.1, ⟪f.toFun r, HirotaSatsumaState.spatialPairCLM
          (classicalInhomCurve hcond U₀ f r)⟫_ℝ ≤ B * M := by
        have hint1 : IntegrableOn (fun r ↦ ⟪f.toFun r, HirotaSatsumaState.spatialPairCLM
            (classicalInhomCurve hcond U₀ f r)⟫_ℝ) (Ioo 0 t.1) volume := by
          have hcont :=
            (innerSL ℝ (E := SpatialPairL2 L)).isBoundedBilinearMap.continuous.comp_continuousOn
              (f.continuous_toFun.continuousOn.prodMk
                (HirotaSatsumaState.spatialPairCLM.continuous.comp_continuousOn
                  (continuousOn_classicalInhomCurve hcond U₀ f)))
          exact (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hint2 : IntegrableOn (fun r ↦ ‖f.toFun r‖ * M) (Ioo 0 t.1) volume :=
          ((f.continuous_toFun.norm.mul continuous_const).continuousOn.integrableOn_Icc).mono_set
            Ioo_subset_Icc_self
        calc ∫ r in Ioo 0 t.1, ⟪f.toFun r, HirotaSatsumaState.spatialPairCLM
              (classicalInhomCurve hcond U₀ f r)⟫_ℝ
            ≤ ∫ r in Ioo 0 t.1, ‖f.toFun r‖ * M := by
              refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun r hr ↦ ?_
              refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              have hsp : ‖HirotaSatsumaState.spatialPairCLM
                  (classicalInhomCurve hcond U₀ f r)‖ ≤
                  ‖classicalInhomCurve hcond U₀ f r‖ := by
                rw [HirotaSatsumaState.spatialPairCLM_apply]
                have hsq2 : ‖SpatialPairL2.mkPair (classicalInhomCurve hcond U₀ f r).u
                    (classicalInhomCurve hcond U₀ f r).v‖ ^ 2 ≤
                    ‖classicalInhomCurve hcond U₀ f r‖ ^ 2 := by
                  rw [SpatialPairL2.norm_sq_mkPair, HirotaSatsumaState.norm_sq_eq]
                  linarith [mul_nonneg (mul_nonneg hβ.le hh.le)
                    (sq_nonneg ‖(classicalInhomCurve hcond U₀ f r).z‖)]
                nlinarith [norm_nonneg (SpatialPairL2.mkPair
                    (classicalInhomCurve hcond U₀ f r).u
                    (classicalInhomCurve hcond U₀ f r).v),
                  norm_nonneg (classicalInhomCurve hcond U₀ f r)]
              exact hsp.trans ((ContinuousMap.norm_coe_le_norm (classicalInhomTraj hcond T U₀ f)
                ⟨r, hr.1.le, hr.2.le.trans t.2.2⟩))
          _ = (∫ r in Ioo 0 t.1, ‖f.toFun r‖) * M := MeasureTheory.integral_mul_const _ _
          _ ≤ (∫ r in Ioo 0 T, ‖f.toFun r‖) * M := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              exact setIntegral_mono_set
                (f.continuous_toFun.norm.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo_right t.2.2 h)
          _ = B * M := by dsimp only [B]; rw [norm_classicalForcingToLp_eq_setIntegral]
      linarith
    calc ‖classicalInhomCurve hcond U₀ f t.1‖
        ≤ Real.sqrt (‖classicalInhomCurve hcond U₀ f t.1‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm.le
      _ ≤ Real.sqrt (A ^ 2 + 2 * B * M) := Real.sqrt_le_sqrt hsq
  have hM_sq : M ^ 2 ≤ A ^ 2 + 2 * B * M := by
    calc M ^ 2 ≤ (Real.sqrt (A ^ 2 + 2 * B * M)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hM_le_sqrt 2
      _ = A ^ 2 + 2 * B * M := Real.sq_sqrt hRHS_nn
  have hsub_sq : (M - B) ^ 2 ≤ (A + B) ^ 2 := by
    nlinarith [norm_nonneg (U₀ : HirotaSatsumaState L β h),
      norm_nonneg (classicalForcingToLp L α β h T f)]
  have hMB : M - B ≤ A + B :=
    le_of_sq_le_sq hsub_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))
  linarith [norm_nonneg (U₀ : HirotaSatsumaState L β h)]

lemma memLp_classicalInhomTraceUx (T : ℝ)
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    MemLp (classicalInhomUxL hcond U₀ f) 2 (volume.restrict (Ioo 0 T)) := by
  have hcont : ContinuousOn (classicalInhomUxL hcond U₀ f) (Icc 0 T) :=
    (continuousOn_classicalInhomUxL hcond U₀ f).mono Icc_subset_Ici_self
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

lemma memLp_classicalInhomTraceZ1 (T : ℝ)
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    MemLp (classicalInhomZ1 hcond U₀ f) 2 (volume.restrict (Ioo 0 T)) := by
  have hcont : ContinuousOn (classicalInhomZ1 hcond U₀ f) (Icc 0 T) :=
    (continuousOn_classicalInhomZ1 hcond U₀ f).mono Icc_subset_Ici_self
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

lemma memLp_classicalInhomTraceVx0 (T : ℝ)
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    MemLp (classicalInhomVx0 hcond U₀ f) 2 (volume.restrict (Ioo 0 T)) := by
  have hcont : ContinuousOn (classicalInhomVx0 hcond U₀ f) (Icc 0 T) :=
    (continuousOn_classicalInhomVx0 hcond U₀ f).mono Icc_subset_Ici_self
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

lemma norm_sq_classicalInhomTraces_le (T : ℝ) [Fact (0 < T)]
    (U₀ : hsGeneratorDomain L α β h) (f : ClassicalForcing L α β h) :
    ‖(memLp_classicalInhomTraceUx hcond T U₀ f).toLp _‖ ^ 2 +
      ‖(memLp_classicalInhomTraceZ1 hcond T U₀ f).toLp _‖ ^ 2 +
      ‖(memLp_classicalInhomTraceVx0 hcond T U₀ f).toLp _‖ ^ 2 ≤
      (5 / (2 * dissipationConst α β)) *
        (‖(U₀ : HirotaSatsumaState L β h)‖ + ‖classicalForcingToLp L α β h T f‖) ^ 2 := by
  let hT : 0 < T := Fact.out
  let hβ : 0 < β := Fact.out
  let hh : 0 < h := Fact.out
  let A := ‖(U₀ : HirotaSatsumaState L β h)‖
  let B := ‖classicalForcingToLp L α β h T f‖
  have hK : 0 < dissipationConst α β := dissipationConst_pos hβ hcond
  have hen := totalEnergy_classicalInhomCurve_sub_le hcond U₀ f le_rfl hT.le
  rw [classicalInhomCurve_zero, HirotaSatsumaState.totalEnergy_eq_half_norm_sq,
    HirotaSatsumaState.totalEnergy_eq_half_norm_sq] at hen
  have hEnT_nn : 0 ≤ (1 / 2 : ℝ) * ‖classicalInhomCurve hcond U₀ f T‖ ^ 2 := by positivity
  have hsrc_le : ∫ r in Ioo 0 T, ⟪f.toFun r, HirotaSatsumaState.spatialPairCLM
      (classicalInhomCurve hcond U₀ f r)⟫_ℝ ≤ B * (2 * (A + B)) := by
    have hint1 : IntegrableOn (fun r ↦ ⟪f.toFun r, HirotaSatsumaState.spatialPairCLM
        (classicalInhomCurve hcond U₀ f r)⟫_ℝ) (Ioo 0 T) volume := by
      have hcont :=
        (innerSL ℝ (E := SpatialPairL2 L)).isBoundedBilinearMap.continuous.comp_continuousOn
          (f.continuous_toFun.continuousOn.prodMk
            (HirotaSatsumaState.spatialPairCLM.continuous.comp_continuousOn
              (continuousOn_classicalInhomCurve hcond U₀ f)))
      exact (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun r ↦ ‖f.toFun r‖ * (2 * (A + B))) (Ioo 0 T) volume :=
      ((f.continuous_toFun.norm.mul continuous_const).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    calc ∫ r in Ioo 0 T, ⟪f.toFun r, HirotaSatsumaState.spatialPairCLM
          (classicalInhomCurve hcond U₀ f r)⟫_ℝ
        ≤ ∫ r in Ioo 0 T, ‖f.toFun r‖ * (2 * (A + B)) := by
          refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun r hr ↦ ?_
          refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          have hsp : ‖HirotaSatsumaState.spatialPairCLM
              (classicalInhomCurve hcond U₀ f r)‖ ≤
              ‖classicalInhomCurve hcond U₀ f r‖ := by
            rw [HirotaSatsumaState.spatialPairCLM_apply]
            have hsq2 : ‖SpatialPairL2.mkPair (classicalInhomCurve hcond U₀ f r).u
                (classicalInhomCurve hcond U₀ f r).v‖ ^ 2 ≤
                ‖classicalInhomCurve hcond U₀ f r‖ ^ 2 := by
              rw [SpatialPairL2.norm_sq_mkPair, HirotaSatsumaState.norm_sq_eq]
              linarith [mul_nonneg (mul_nonneg hβ.le hh.le)
                (sq_nonneg ‖(classicalInhomCurve hcond U₀ f r).z‖)]
            nlinarith [norm_nonneg (SpatialPairL2.mkPair
                (classicalInhomCurve hcond U₀ f r).u
                (classicalInhomCurve hcond U₀ f r).v),
              norm_nonneg (classicalInhomCurve hcond U₀ f r)]
          exact hsp.trans ((ContinuousMap.norm_coe_le_norm (classicalInhomTraj hcond T U₀ f)
            ⟨r, hr.1.le, hr.2.le⟩).trans (norm_classicalInhomTraj_le hcond T U₀ f))
      _ = (∫ r in Ioo 0 T, ‖f.toFun r‖) * (2 * (A + B)) := MeasureTheory.integral_mul_const _ _
      _ = B * (2 * (A + B)) := by dsimp only [B]; rw [norm_classicalForcingToLp_eq_setIntegral]
  have htr_eq : ‖(memLp_classicalInhomTraceUx hcond T U₀ f).toLp _‖ ^ 2 +
      ‖(memLp_classicalInhomTraceZ1 hcond T U₀ f).toLp _‖ ^ 2 +
      ‖(memLp_classicalInhomTraceVx0 hcond T U₀ f).toLp _‖ ^ 2 =
      ∫ r in Ioo 0 T, ((classicalInhomUxL hcond U₀ f r) ^ 2 +
        (classicalInhomZ1 hcond U₀ f r) ^ 2 +
        (classicalInhomVx0 hcond U₀ f r) ^ 2) := by
    have h1 := Lp.integral_norm_sq_eq_norm_sq
      ((memLp_classicalInhomTraceUx hcond T U₀ f).toLp _)
    have h2 := Lp.integral_norm_sq_eq_norm_sq
      ((memLp_classicalInhomTraceZ1 hcond T U₀ f).toLp _)
    have h3 := Lp.integral_norm_sq_eq_norm_sq
      ((memLp_classicalInhomTraceVx0 hcond T U₀ f).toLp _)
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
    have hc3 : ‖(memLp_classicalInhomTraceVx0 hcond T U₀ f).toLp _‖ ^ 2 =
        ∫ r in Ioo 0 T, (classicalInhomVx0 hcond U₀ f r) ^ 2 := by
      rw [← h3]; refine integral_congr_ae ?_
      filter_upwards [(memLp_classicalInhomTraceVx0 hcond T U₀ f).coeFn_toLp] with r hr
      rw [hr, Real.norm_eq_abs, sq_abs]
    have hi1 : IntegrableOn (fun r ↦ (classicalInhomUxL hcond U₀ f r) ^ 2)
        (Ioo 0 T) volume :=
      (((continuousOn_classicalInhomUxL hcond U₀ f).mono Icc_subset_Ici_self).pow
        2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun r ↦ (classicalInhomZ1 hcond U₀ f r) ^ 2)
        (Ioo 0 T) volume :=
      (((continuousOn_classicalInhomZ1 hcond U₀ f).mono Icc_subset_Ici_self).pow
        2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi3 : IntegrableOn (fun r ↦ (classicalInhomVx0 hcond U₀ f r) ^ 2)
        (Ioo 0 T) volume :=
      (((continuousOn_classicalInhomVx0 hcond U₀ f).mono Icc_subset_Ici_self).pow
        2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hc1, hc2, hc3, ← integral_add hi1 hi2]
    exact (integral_add (hi1.add hi2) hi3).symm
  rw [htr_eq]
  have hmul : dissipationConst α β * ∫ r in Ioo 0 T,
      ((classicalInhomUxL hcond U₀ f r) ^ 2 +
        (classicalInhomZ1 hcond U₀ f r) ^ 2 +
        (classicalInhomVx0 hcond U₀ f r) ^ 2) ≤ (5 / 2 : ℝ) * (A + B) ^ 2 := by
    nlinarith [norm_nonneg (U₀ : HirotaSatsumaState L β h),
      norm_nonneg (classicalForcingToLp L α β h T f)]
  calc ∫ r in Ioo 0 T, ((classicalInhomUxL hcond U₀ f r) ^ 2 +
        (classicalInhomZ1 hcond U₀ f r) ^ 2 +
        (classicalInhomVx0 hcond U₀ f r) ^ 2)
      ≤ ((5 / 2 : ℝ) * (A + B) ^ 2) / dissipationConst α β := (le_div_iff₀ hK).2 (by linarith)
    _ = (5 / (2 * dissipationConst α β)) * (A + B) ^ 2 := by ring

end ClassicalInhomEstimates

end Papers.arxiv_2408_15705

end


