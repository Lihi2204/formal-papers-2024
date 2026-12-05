module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, "Berwald m-Kropina spaces of
   arbitrary signature: Metrizability and Ricci-flatness", arXiv:2407.00094,
   https://arxiv.org/abs/2407.00094, DOI: https://doi.org/10.1063/5.0227285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.BerwaldRicci
public import PaperLib.Geometry.Finsler.MKropinaBerwald
public import PaperLib.Geometry.PseudoRiemannian.Brinkmann
public import PaperLib.Geometry.PseudoRiemannian.ConformalMetric

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2407_00094.Metrizability
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Null Metrizability Classification for Berwald $m$-Kropina Spaces

This module formalizes Proposition 12 of Sjors Heefer, *Berwald $m$-Kropina spaces of arbitrary
signature: Metrizability and Ricci-flatness* (`arXiv:2407.00094v3`), under standard Lean axioms.

## Formalized Results

1. **Proposition 12** (`prop:null_metrization_classification`,
   `prop12_null_metrization_classification`, `prop12_null_metrization_explicit`): characterization
   of local metrizability for Berwald $m$-Kropina spaces with null $1$-form $b$ in terms of local
   conformal Brinkmann coordinates (Eqs. (25)–(26)), the $\psi$-independent expression (Eq. (27))
   for $F$, and the explicit local metrization by the unrescaled Brinkmann metric.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00094

open Bundle CovariantDerivative FiberBundle FinslerGeometry Manifold Module Set TopologicalSpace
open PseudoRiemannian (brinkmannBilinForm brinkmannBilinForm_apply
  brinkmannBilinForm_nondegenerate_iff exists_brinkmannChart_of_parallel_null_oneForm
  isParallel_and_null_of_brinkmannChart restrictCovariantDerivative
  restrictCovariantDerivative_apply_of_eventuallyEq restrictCovariantDerivative_torsion_eq_zero)
open TauCeti.Manifold (ContMDiffNondegenerateMetric tangentSpaceOpenEquiv)
open scoped ContDiff Manifold Topology

/-! ### 1. Helpers for Charts and Conformal Restriction -/

section ChartHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Membership in a product metric ball in `ℝ × ℝ × (Fin k → ℝ)` splits into coordinate intervals
and a transverse metric ball. -/
lemma mem_ball_prod_iff {k : ℕ} (z₀ z : ℝ × ℝ × (Fin k → ℝ)) (δ : ℝ) :
    z ∈ Metric.ball z₀ δ ↔
      z.1 ∈ Set.Ioo (z₀.1 - δ) (z₀.1 + δ) ∧
      z.2.1 ∈ Set.Ioo (z₀.2.1 - δ) (z₀.2.1 + δ) ∧
      z.2.2 ∈ Metric.ball z₀.2.2 δ := by
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq,
    abs_sub_lt_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h3⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The manifold derivatives of a smooth local coordinate chart `φ` and its inverse `φ.symm` are
mutual continuous linear inverses at every point in `φ.source`. -/
lemma isInvertible_mfderiv_chart_and_symm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : OpenPartialHomeomorph M F}
    (hφ_src : ContMDiffOn I 𝓘(ℝ, F) ∞ φ φ.source)
    (hφ_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ φ.symm φ.target) {y : M} (hy : y ∈ φ.source) :
    (mfderiv 𝓘(ℝ, F) I φ.symm (φ y)).comp (mfderiv I 𝓘(ℝ, F) φ y) =
        ContinuousLinearMap.id ℝ (TangentSpace I y) ∧
      (mfderiv I 𝓘(ℝ, F) φ y).comp (mfderiv 𝓘(ℝ, F) I φ.symm (φ y)) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F) (φ y)) := by
  have hc_d := (hφ_src.contMDiffAt (φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcs_d := (hφ_tgt.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hy))).mdifferentiableAt
    (by simp)
  have hleft : (mfderiv 𝓘(ℝ, F) I φ.symm (φ y)).comp (mfderiv I 𝓘(ℝ, F) φ y) =
      ContinuousLinearMap.id ℝ (TangentSpace I y) :=
    (((hcs_d.hasMFDerivAt.comp y hc_d.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (φ.open_source.mem_nhds hy) fun y' hy' ↦
        (φ.left_inv hy').symm)).mfderiv).symm.trans (hasMFDerivAt_id y).mfderiv
  have hc_ds : HasMFDerivAt I 𝓘(ℝ, F) φ (φ.symm (φ y)) (mfderiv I 𝓘(ℝ, F) φ y) := by
    rw [φ.left_inv hy]; exact hc_d.hasMFDerivAt
  have hright : (mfderiv I 𝓘(ℝ, F) φ y).comp (mfderiv 𝓘(ℝ, F) I φ.symm (φ y)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F) (φ y)) :=
    (((hc_ds.comp (φ y) hcs_d.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (φ.open_target.mem_nhds (φ.map_source hy)) fun z hz ↦
        (φ.right_inv hz).symm)).mfderiv).symm.trans (hasMFDerivAt_id (φ y)).mfderiv
  exact ⟨hleft, hright⟩

/-- Any smooth chart `φ : OpenPartialHomeomorph M F` onto a normed space `F` of the same finite
dimension as `E` satisfies `OpenPartialHomeomorph.IsExtendTransChart I ∞`. -/
lemma isExtendTransChart_of_contMDiffOn [I.Boundaryless] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hfin : Module.finrank ℝ E = Module.finrank ℝ F) {φ : OpenPartialHomeomorph M F}
    (hφ_src : ContMDiffOn I 𝓘(ℝ, F) ∞ φ φ.source)
    (hφ_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ φ.symm φ.target) :
    φ.IsExtendTransChart I ∞ := by
  let eL : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hfin).toContinuousLinearEquiv
  let Ψ : E ≃ₜ F := eL.toHomeomorph
  let c : OpenPartialHomeomorph M H :=
    φ.transHomeomorph (Ψ.symm.trans I.toHomeomorph.symm)
  have hc_src : ContMDiffOn I I ∞ c c.source := by
    have h1 : ContMDiffOn I I ∞ (I.symm ∘ eL.symm ∘ φ) φ.source :=
      I.contMDiffOn_symm.comp (eL.symm.contDiff.contMDiff.comp_contMDiffOn hφ_src)
        (fun _ _ ↦ by rw [I.range_eq_univ]; trivial)
    refine h1.congr fun x _ ↦ ?_
    simp [c, Ψ, ModelWithCorners.toHomeomorph_symm_apply]
  have hc_tgt : ContMDiffOn I I ∞ c.symm c.target := by
    have h1 : ContMDiffOn I I ∞ (φ.symm ∘ eL ∘ I) c.target :=
      hφ_tgt.comp (eL.contDiff.contMDiff.comp I.contMDiff).contMDiffOn fun y hy ↦ by
        simpa [c, Ψ, ModelWithCorners.toHomeomorph_apply] using hy
    refine h1.congr fun y _ ↦ ?_
    simp [c, Ψ, ModelWithCorners.toHomeomorph_apply]
  have hc_mem : c ∈ IsManifold.maximalAtlas I ∞ M :=
    c.mem_maximalAtlas_of_contMDiffOn hc_src hc_tgt
  have hce : c.extendTrans I Ψ = φ := by
    ext x
    · simp only [OpenPartialHomeomorph.extendTrans_apply, c,
        OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, Homeomorph.trans_apply,
        ← ModelWithCorners.toHomeomorph_apply, Homeomorph.apply_symm_apply, Ψ]
    · simp only [OpenPartialHomeomorph.extendTrans_symm_apply, c,
        OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply,
        Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
        ← ModelWithCorners.toHomeomorph_symm_apply, Homeomorph.apply_symm_apply, Ψ]
    · simp [c]
  rw [← hce]
  exact OpenPartialHomeomorph.isExtendTransChart_extendTrans hc_mem eL.contDiff eL.symm.contDiff

/-- Restrict a smooth chart `φ : OpenPartialHomeomorph M F` around `p₀` to the open submanifold
`U := ⟨φ.source, φ.open_source⟩`. -/
lemma restrictChartToSource [I.Boundaryless] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hfin : Module.finrank ℝ E = Module.finrank ℝ F) {φ : OpenPartialHomeomorph M F}
    {p₀ : M} (hp₀ : p₀ ∈ φ.source)
    (hφ_src : ContMDiffOn I 𝓘(ℝ, F) ∞ φ φ.source)
    (hφ_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ φ.symm φ.target) :
    let U : Opens M := ⟨φ.source, φ.open_source⟩
    ∃ cU : OpenPartialHomeomorph U F,
      cU.source = Set.univ ∧ cU.target = φ.target ∧
      (∀ x : U, cU x = φ (x : M)) ∧
      (∀ z ∈ φ.target, (cU.symm z : M) = φ.symm z) ∧
      ContMDiffOn I 𝓘(ℝ, F) ∞ cU cU.source ∧
      ContMDiffOn 𝓘(ℝ, F) I ∞ cU.symm cU.target ∧
      cU.IsExtendTransChart I ∞ ∧
      (∀ z ∈ φ.target, ∀ ξ : F,
        tangentSpaceOpenEquiv (I := I) (cU.symm z) (mfderiv 𝓘(ℝ, F) I cU.symm z ξ) =
          mfderiv 𝓘(ℝ, F) I φ.symm z ξ) := by
  classical
  intro U
  let invF : F → U := fun z ↦ if hz : z ∈ φ.target then ⟨φ.symm z, φ.map_target hz⟩ else ⟨p₀, hp₀⟩
  have hinv_cont : ContinuousOn invF φ.target := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hval : Continuous (fun z : φ.target ↦ (invF z : M)) := by
      have h1 : Continuous (φ.target.domRestrict φ.symm) :=
        continuousOn_iff_continuous_domRestrict.1 φ.continuousOn_invFun
      refine h1.congr fun z ↦ ?_
      simp [Set.domRestrict_apply, invF, z.2]
    exact hval.subtype_mk (fun z ↦ (invF z).2)
  let cU : OpenPartialHomeomorph U F :=
    { toFun := fun x ↦ φ (x : M)
      invFun := invF
      source := Set.univ
      target := φ.target
      map_source' := fun x _ ↦ φ.map_source x.2
      map_target' := fun _ _ ↦ trivial
      left_inv' := fun x _ ↦ Subtype.ext (by
        dsimp only [invF]
        rw [dite_eq_left (φ.map_source x.2)]
        exact φ.left_inv x.2)
      right_inv' := fun z hz ↦ by
        dsimp only [invF]
        rw [dite_eq_left hz, φ.right_inv hz]
      open_source := isOpen_univ
      open_target := φ.open_target
      continuousOn_toFun := φ.continuousOn_toFun.comp continuous_subtype_val.continuousOn
        (fun x _ ↦ x.2)
      continuousOn_invFun := hinv_cont }
  have hcU_symm_val : ∀ z ∈ φ.target, (cU.symm z : M) = φ.symm z := fun z hz ↦ by
    change (invF z : M) = φ.symm z
    dsimp only [invF]
    rw [dite_eq_left hz]
  have hcU_src : ContMDiffOn I 𝓘(ℝ, F) ∞ cU cU.source :=
    hφ_src.comp contMDiff_subtype_val.contMDiffOn (fun x _ ↦ x.2)
  have hcU_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ cU.symm cU.target := by
    intro z hz
    have hsub : ContMDiffAt 𝓘(ℝ, F) I ∞ ((Subtype.val : U → M) ∘ cU.symm) z := by
      refine (hφ_tgt.contMDiffAt (φ.open_target.mem_nhds hz)).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_target.mem_nhds hz] with w hw
      exact hcU_symm_val w hw
    exact ((TauCeti.ContMDiffAt.subtypeVal_comp_iff U cU.symm z).1 hsub).contMDiffWithinAt
  refine ⟨cU, rfl, rfl, fun _ ↦ rfl, hcU_symm_val, hcU_src, hcU_tgt,
    isExtendTransChart_of_contMDiffOn hfin hcU_src hcU_tgt, fun z hz ξ ↦ ?_⟩
  have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I) (J := 𝓘(ℝ, F))
    (f := cU.symm) (x := z) ξ
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, ← h1]
  have hev : ((Subtype.val : U → M) ∘ cU.symm) =ᶠ[𝓝 z] φ.symm := by
    filter_upwards [φ.open_target.mem_nhds hz] with w hw
    exact hcU_symm_val w hw
  exact DFunLike.congr_fun hev.mfderiv_eq ξ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Lift a smooth chart `cU : OpenPartialHomeomorph U F` on an open subset `U : Opens M` to a
smooth ambient chart `φ : OpenPartialHomeomorph M F`. -/
lemma liftChartFromOpen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens M} {cU : OpenPartialHomeomorph U F}
    (hcU_src : ContMDiffOn I 𝓘(ℝ, F) ∞ cU cU.source)
    (hcU_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ cU.symm cU.target) :
    ∃ φ : OpenPartialHomeomorph M F,
      φ.source = Subtype.val '' cU.source ∧
      φ.target = cU.target ∧
      (∀ x : U, x ∈ cU.source → φ (x : M) = cU x) ∧
      (∀ z ∈ cU.target, φ.symm z = (cU.symm z : M)) ∧
      ContMDiffOn I 𝓘(ℝ, F) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, F) I ∞ φ.symm φ.target ∧
      (∀ z ∈ cU.target, ∀ ξ : F,
        mfderiv 𝓘(ℝ, F) I φ.symm z ξ =
          tangentSpaceOpenEquiv (I := I) (cU.symm z) (mfderiv 𝓘(ℝ, F) I cU.symm z ξ)) := by
  classical
  let toF : M → F := fun x ↦ if hx : x ∈ U then cU ⟨x, hx⟩ else 0
  let φ : OpenPartialHomeomorph M F :=
    { toFun := toF
      invFun := fun z ↦ (cU.symm z : M)
      source := Subtype.val '' cU.source
      target := cU.target
      map_source' := by
        rintro x ⟨y, hy, rfl⟩
        dsimp only [toF]
        rw [dite_eq_left y.2]
        exact cU.map_source hy
      map_target' := fun z hz ↦ ⟨cU.symm z, cU.map_target hz, rfl⟩
      left_inv' := by
        rintro x ⟨y, hy, rfl⟩
        dsimp only [toF]
        rw [dite_eq_left y.2, cU.left_inv hy]
      right_inv' := fun z hz ↦ by
        dsimp only [toF]
        rw [dite_eq_left (cU.symm z).2, Subtype.coe_eta, cU.right_inv hz]
      open_source := U.isOpen.isOpenMap_subtype_val _ cU.open_source
      open_target := cU.open_target
      continuousOn_toFun := by
        rintro x ⟨y, hy, rfl⟩
        have hc : ContinuousAt (fun w : U ↦ cU w) y :=
          cU.continuousOn_toFun.continuousAt (cU.open_source.mem_nhds hy)
        have hcont : ContinuousAt toF (y : M) := by
          rw [← U.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff]
          refine hc.congr ?_
          filter_upwards with w
          dsimp only [Function.comp_apply, toF]
          rw [dite_eq_left w.2]
        exact hcont.continuousWithinAt
      continuousOn_invFun := continuous_subtype_val.comp_continuousOn cU.continuousOn_invFun }
  have hφ_src : ContMDiffOn I 𝓘(ℝ, F) ∞ φ φ.source := by
    rintro x ⟨y, hy, rfl⟩
    have hext : ContMDiffAt I 𝓘(ℝ, F) ∞ (Subtype.val.extend cU (fun _ ↦ (0 : F))) (y : M) :=
      (hcU_src.contMDiffAt (cU.open_source.mem_nhds hy)).extend_subtypeVal (fun _ ↦ (0 : F))
    refine (hext.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [U.isOpen.mem_nhds y.2] with z hz
    have hzU : z ∈ U := hz
    change toF z = Subtype.val.extend cU (fun _ ↦ (0 : F)) (⟨z, hzU⟩ : U)
    dsimp only [toF]
    rw [dite_eq_left hzU, Subtype.val_injective.extend_apply cU (fun _ ↦ (0 : F)) ⟨z, hzU⟩]
  have hφ_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ φ.symm φ.target :=
    contMDiff_subtype_val.comp_contMDiffOn hcU_tgt
  refine ⟨φ, rfl, rfl, fun x _ ↦ by
      change toF (x : M) = cU x; dsimp only [toF]; rw [dite_eq_left x.2],
    fun _ _ ↦ rfl, hφ_src, hφ_tgt, fun z _ ξ ↦ ?_⟩
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I) (J := 𝓘(ℝ, F))
    (f := cU.symm) (x := z) ξ

end ChartHelpers

section ConformalRestrictHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mvfderiv_exp_const_mul' {ψ : M → ℝ} {x : M} (hψ : MDiffAt ψ x) (r : ℝ)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.exp (r * ψ y)) x u = r * Real.exp (r * ψ x) * mvfderiv I ψ x u := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (r * t)) (Real.exp (r * ψ x) * r) (ψ x) := by
    simpa using ((hasDerivAt_id (ψ x)).const_mul r).exp
  have hm := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (φ := fun t : ℝ ↦ Real.exp (r * t)) hd.differentiableAt hψ u
  change mvfderiv I ((fun t : ℝ ↦ Real.exp (r * t)) ∘ ψ) x u = _
  rw [hm, hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- The Levi-Civita connection of the conformally rescaled metric `e^{-2mψ} g` is obtained from the
Levi-Civita connection of `g` by adding `(-m) • g.conformalTwistForm f` when `dψ = f`. -/
lemma isLeviCivitaConnection_rescale_neg_two_mul
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsLeviCivitaConnection cov)
    {f : (x : M) → TangentSpace I x →L[ℝ] ℝ} (m : ℝ)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hdψ : ∀ x : M, mvfderiv I ψ x = f x) :
    let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * m * ψ x)) :=
      Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
    (g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ
        (fun _ ↦ (Real.exp_pos _).ne')).IsLeviCivitaConnection
      (cov.addOneForm ((-m) • g.conformalTwistForm f)) := by
  intro hφ
  have hψm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (-m) * ψ y) := contMDiff_const.mul hψ
  have hlc := hcov.rescale_exp hψm
  have hmet :
      g.rescale (fun y ↦ Real.exp (2 * ((-m) * ψ y)))
          (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψm))
          (fun _ ↦ (Real.exp_pos _).ne') =
        g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne') := by
    ext x v w
    simp only [ContMDiffNondegenerateMetric.rescale_apply]
    congr 2; ring
  have htw : g.conformalTwistForm (mvfderiv I (fun y ↦ (-m) * ψ y)) =
      (-m) • g.conformalTwistForm f := by
    ext x u v
    have hd : mvfderiv I (fun y ↦ (-m) * ψ y) x = (-m) • f x := by
      have hm_eq : (fun y ↦ (-m) * ψ y) = (-m) • ψ := rfl
      rw [hm_eq, TauCeti.mvfderiv_const_smul_field, hdψ x]
    have hsm := g.conformalTwistForm_smul (fun _ : M ↦ -m) f x
    have harg : g.conformalTwistForm (mvfderiv I (fun y ↦ (-m) * ψ y)) x =
        g.conformalTwistForm ((fun _ : M ↦ -m) • f) x := by
      ext a c
      simp only [ContMDiffNondegenerateMetric.conformalTwistForm_apply, hd]
      rfl
    rw [harg, hsm]; rfl
  rwa [hmet, htw] at hlc

private lemma hom_eq_of_covariantDerivative_eq'
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (heq : ∀ (σ : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% σ) x → cov₁ σ x = cov₂ σ x)
    {β : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hβ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y (β y)) x) :
    cov₁.hom (CovariantDerivative.trivial ℝ) β x =
      cov₂.hom (CovariantDerivative.trivial ℝ) β x := by
  ext u v
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  rw [← FiberBundle.extend_apply_self E v,
    cov₁.hom_apply (CovariantDerivative.trivial ℝ) hβ hV u,
    cov₂.hom_apply (CovariantDerivative.trivial ℝ) hβ hV u, heq V x hV]

/-- If a torsion-free covariant derivative `cov₂` agrees with a Levi-Civita connection `cov₁` of
`g` on all differentiable tangent vector fields, then `cov₂` is also a Levi-Civita connection of
`g`. -/
lemma isLeviCivitaConnection_of_covariantDerivative_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h₁ : g.IsLeviCivitaConnection cov₁) (ht₂ : cov₂.torsion = 0)
    (heq : ∀ (σ : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% σ) x → cov₁ σ x = cov₂ σ x) :
    g.IsLeviCivitaConnection cov₂ := by
  refine ⟨?_, ht₂⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  rw [← heq Y x hY, ← heq Z x hZ]
  exact h₁.isMetricCompatible.mvfderiv_eq hY hZ v

omit [FiniteDimensional ℝ E] in
private lemma exists_local_ambient_extension_section' (U : Opens M)
    {Y : Π y : U, TangentSpace I y} {x : U} (hY : MDiffAt (T% Y) x) :
    ∃ Z : Π z : M, TangentSpace I z, MDiffAt (T% Z) (x : M) ∧
      ∀ᶠ y in 𝓝 x, tangentSpaceOpenEquiv (I := I) y (Y y) = Z (y : M) := by
  classical
  let eU := trivializationAt E (TangentSpace I : U → Type _) x
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x : M)
  let f₀ : U → E := fun y ↦ (eU ⟨y, Y y⟩).2
  let f : M → E := fun z ↦ if hz : z ∈ U then f₀ ⟨z, hz⟩ else 0
  have hf : MDiffAt f (x : M) := TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.1 <| by
    rw [show f ∘ (Subtype.val : U → M) = f₀ from funext fun y ↦ dite_eq_left y.2]
    simpa only [mdifferentiableAt_section] using hY
  have hZ : MDiffAt (T% (fun z ↦ eM.symm z (f z))) (x : M) := by
    rw [mdifferentiableAt_section]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [eM.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (x : M))] with z hz
    exact congrArg Prod.snd (eM.apply_mk_symm hz (f z))
  refine ⟨fun z ↦ eM.symm z (f z), hZ, ?_⟩
  filter_upwards [eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x),
    continuousAt_subtype_val.eventually (eM.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E _ (x : M))),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x]
    with y hyU hyM hs
  have hYeq : eU.symmL ℝ y (f₀ y) = Y y := by
    simpa only [f₀, eU.symmL_apply hyU] using eU.symm_apply_apply_mk hyU (Y y)
  dsimp only [f]; rw [← hYeq, hs (f₀ y), dite_eq_left y.2, eM.symmL_apply hyM]

/-- Restricting a Levi-Civita connection of `g` to an open subset `U` yields a Levi-Civita
connection of the restricted metric `g.restrictOpenTangentSpace U`. -/
lemma isLeviCivitaConnection_restrict
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hg : g.IsLeviCivitaConnection cov) (U : Opens M) :
    (g.restrictOpenTangentSpace U).IsLeviCivitaConnection
      (restrictCovariantDerivative cov U) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨?_, restrictCovariantDerivative_torsion_eq_zero hg.torsion U⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  obtain ⟨YM, hYM, hevY⟩ := exists_local_ambient_extension_section' U hY
  obtain ⟨ZM, hZM, hevZ⟩ := exists_local_ambient_extension_section' U hZ
  have hev_g : (fun y : U ↦ g.restrictOpenTangentSpace U y (Y y) (Z y)) =ᶠ[𝓝 x]
      (fun z ↦ g z (YM z) (ZM z)) ∘ (Subtype.val : U → M) := by
    filter_upwards [hevY, hevZ] with y hy hz; simp [hy, hz]
  have hlhs : mvfderiv I (fun y : U ↦ g.restrictOpenTangentSpace U y (Y y) (Z y)) x v =
      mvfderiv I (fun z ↦ g z (YM z) (ZM z)) (x : M) (tangentSpaceOpenEquiv (I := I) x v) := by
    rw [DFunLike.congr_fun hev_g.mvfderiv_eq v, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ))
      (f := fun z ↦ g z (YM z) (ZM z)) v
  rw [hlhs, hg.isMetricCompatible.mvfderiv_eq hYM hZM (tangentSpaceOpenEquiv (I := I) x v),
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    restrictCovariantDerivative_apply_of_eventuallyEq cov U hY hYM hevY v,
    restrictCovariantDerivative_apply_of_eventuallyEq cov U hZ hZM hevZ v,
    hevY.self_of_nhds, hevZ.self_of_nhds, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
/-- Smoothness of a `1`-form restricted to an open submanifold `U`. -/
lemma contMDiff_restrictOneForm
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)))
    (U : Opens M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y
        ((α (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap)) := by
  let η : TauCeti.SmoothForm I M ℝ 1 :=
    ⟨fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) (α x),
      (TauCeti.isSmoothForm_ofSubsingleton_iff.2 hα).mem_smoothBundleForms⟩
  have hpb : TauCeti.IsSmoothForm I ∞
      (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val η).1 :=
    (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val η).isSmoothForm
  have heq : (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val η).1 =
      fun y : U ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1)
        ((α (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap) := by
    ext y v
    simp only [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply, η,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    have hval : (mfderiv% (Subtype.val : U → M) y) (v 0) = v 0 := by
      have h := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := I) (f := id) (x := y) (v 0)
      rw [Function.id_comp, mfderiv_id] at h
      exact h
    rw [hval]
  rw [heq] at hpb
  exact TauCeti.isSmoothForm_ofSubsingleton_iff.1 hpb

/-- Raising indices commutes with restricting a `1`-form to an open submanifold `U`. -/
lemma sharp_restrictOneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : U) :
    (g.restrictOpenTangentSpace U).sharp x
        ((α (x : M)).comp (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap) =
      (tangentSpaceOpenEquiv (I := I) x).symm (g.sharp (x : M) (α (x : M))) := by
  rw [eq_comm, (g.restrictOpenTangentSpace U).eq_sharp_iff]
  intro w
  rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContinuousLinearEquiv.apply_symm_apply, g.apply_sharp_apply]
  rfl

private lemma isMKropinaBerwaldOneForm_restrict'
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    {m : ℝ} (hmkb : IsMKropinaBerwaldOneForm g cov b m f) (U : Opens M) :
    IsMKropinaBerwaldOneForm (g.restrictOpenTangentSpace U)
      (restrictCovariantDerivative cov U)
      (fun y : U ↦ (b (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap) m
      (fun y : U ↦ (f (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap) := by
  rw [isMKropinaBerwaldOneForm_iff]
  intro x u v
  let bU : (y : U) → TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (b (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap
  have hbU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y (bU y)) :=
    contMDiff_restrictOneForm hb U
  let V : Π y : U, TangentSpace I y := FiberBundle.extend E v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  obtain ⟨VM, hVM, hevV⟩ := exists_local_ambient_extension_section' U hV
  have hev_b : (fun y : U ↦ bU y (V y)) =ᶠ[𝓝 x]
      (fun z : M ↦ b z (VM z)) ∘ (Subtype.val : U → M) := by
    filter_upwards [hevV] with y hy
    simp only [bU, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hy]
  have hmvf : mvfderiv I (fun y : U ↦ bU y (V y)) x u =
      mvfderiv I (fun z : M ↦ b z (VM z)) (x : M) (tangentSpaceOpenEquiv (I := I) x u) := by
    rw [DFunLike.congr_fun hev_b.mvfderiv_eq u, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ))
      (f := fun z : M ↦ b z (VM z)) u
  have hhomU : (restrictCovariantDerivative cov U).hom (CovariantDerivative.trivial ℝ) bU x u v =
      cov.hom (CovariantDerivative.trivial ℝ) b (x : M)
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v) := by
    rw [← hVx, (restrictCovariantDerivative cov U).hom_apply
        (CovariantDerivative.trivial ℝ) ((hbU.mdifferentiable (by simp)) x) hV u,
      CovariantDerivative.trivial_apply, hmvf,
      restrictCovariantDerivative_apply_of_eventuallyEq cov U hV hVM hevV u]
    have hVMx : VM (x : M) = tangentSpaceOpenEquiv (I := I) x (V x) := hevV.self_of_nhds.symm
    rw [← hVMx, cov.hom_apply (CovariantDerivative.trivial ℝ)
        ((hb.mdifferentiable (by simp)) (x : M)) hVM (tangentSpaceOpenEquiv (I := I) x u),
      CovariantDerivative.trivial_apply]
    simp only [bU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  change (restrictCovariantDerivative cov U).hom (CovariantDerivative.trivial ℝ) bU x u v = _
  rw [hhomU, isMKropinaBerwaldOneForm_iff.1 hmkb (x : M) (tangentSpaceOpenEquiv (I := I) x u)
      (tangentSpaceOpenEquiv (I := I) x v),
    sharp_restrictOneForm, sharp_restrictOneForm,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Restricting a conformally twisted covariant derivative `cov + (-m) • C_g(f)` to an open subset
`U` agrees with applying the conformal twist directly to the restricted metric, connection, and
`1`-form. -/
lemma restrictCovariantDerivative_conformalTwist_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {f : (x : M) → TangentSpace I x →L[ℝ] ℝ} {m : ℝ}
    (hcov'_eq : ∀ (σ : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% σ) x →
      cov' σ x = (cov.addOneForm ((-m) • g.conformalTwistForm f)) σ x)
    (U : Opens M) (Y : Π y : U, TangentSpace I y) (x : U) (hY : MDiffAt (T% Y) x) :
    let gU := g.restrictOpenTangentSpace U
    let fU : (y : U) → TangentSpace I y →L[ℝ] ℝ :=
      fun y ↦ (f (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap
    let covU := restrictCovariantDerivative cov U
    restrictCovariantDerivative cov' U Y x =
      (covU.addOneForm ((-m) • gU.conformalTwistForm fU)) Y x := by
  intro gU fU covU
  obtain ⟨YM, hYM, hevY⟩ := exists_local_ambient_extension_section' U hY
  ext v
  rw [restrictCovariantDerivative_apply_of_eventuallyEq cov' U hY hYM hevY v,
    hcov'_eq YM (x : M) hYM, CovariantDerivative.addOneForm_apply,
    CovariantDerivative.addOneForm_apply]
  simp only [add_apply, map_add, Pi.smul_apply, smul_apply,
    map_smul, ContMDiffNondegenerateMetric.conformalTwistForm_apply, covU]
  rw [restrictCovariantDerivative_apply_of_eventuallyEq cov U hY hYM hevY v]
  congr 1
  apply (tangentSpaceOpenEquiv (I := I) x).injective
  rw [map_smul, map_smul]
  congr 1
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp only [map_sub, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    hevY.self_of_nhds, fU, gU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply, sharp_restrictOneForm]

/-- From parallelness of `e^{-(1+m)ψ} b` with respect to `cov.addOneForm ((-m) • twist(dψ))`,
deduce that `dψ` satisfies the `m`-Kropina Berwald one-form equation for `(g, cov, b, m)`. -/
private lemma isMKropinaBerwaldOneForm_of_hom_exp_smul_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    {m : ℝ} {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hpar : ∀ x : M, (cov.addOneForm ((-m) • g.conformalTwistForm (mvfderiv I ψ))).hom
      (CovariantDerivative.trivial ℝ) (fun y ↦ Real.exp (-(1 + m) * ψ y) • b y) x = 0) :
    IsMKropinaBerwaldOneForm g cov b m (mvfderiv I ψ) := by
  rw [isMKropinaBerwaldOneForm_iff]
  intro x u v
  have hψ_at : MDiffAt ψ x := (hψ.mdifferentiable (by simp)) x
  have hexp_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (-(1 + m) * ψ y)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
  have h0 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v) (hpar x)
  rw [PseudoRiemannian.hom_trivial_smul_apply
      (cov.addOneForm ((-m) • g.conformalTwistForm (mvfderiv I ψ)))
      ((hexp_sm.mdifferentiable (by simp)) x) ((hb.mdifferentiable (by simp)) x) u v,
    mvfderiv_exp_const_mul' hψ_at (-(1 + m)) u,
    PseudoRiemannian.hom_addOneForm_conformalTwistForm_apply g cov (mvfderiv I ψ) (-m)
      ((hb.mdifferentiable (by simp)) x) u v] at h0
  simp only [zero_apply] at h0
  have hfact : Real.exp (-(1 + m) * ψ x) *
      (cov.hom (CovariantDerivative.trivial ℝ) b x u v -
        (m * g x (g.sharp x (mvfderiv I ψ x)) (g.sharp x (b x)) * g x u v +
          mvfderiv I ψ x u * b x v - m * b x u * mvfderiv I ψ x v)) = 0 := by
    linarith
  have hdiff := (mul_eq_zero.mp hfact).resolve_left (Real.exp_pos _).ne'
  linarith

/-- On any conformal Brinkmann chart `(φ, ψ, H, W, h)`, the differential `dψ` agrees with the
Berwald one-form `f` everywhere on `φ.source`. -/
lemma mvfderiv_eq_of_conformalBrinkmannChart [I.Boundaryless]
    {k : ℕ} (hdim : Module.finrank ℝ E = k + 2) (hk : 0 < k) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {φ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ))}
    (hφ_src : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ φ φ.source)
    (hφ_tgt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ φ.symm φ.target)
    {ψ : M → ℝ} (hψ : ContMDiffOn I 𝓘(ℝ) ∞ ψ φ.source)
    {H : ℝ × (Fin k → ℝ) → ℝ}
    {W : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ}
    {h : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ}
    (hg_chart : ∀ x ∈ φ.source, ∀ u₁ u₂ : TangentSpace I x,
      g x u₁ u₂ = Real.exp (2 * m * ψ x) *
        brinkmannBilinForm (H ((φ x).1, (φ x).2.2))
          (W ((φ x).1, (φ x).2.2)) (h ((φ x).1, (φ x).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₁)
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₂))
    (hb_chart : ∀ x ∈ φ.source, ∀ u : TangentSpace I x,
      b x u = Real.exp ((1 + m) * ψ x) *
        (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u).1) :
    ∀ x ∈ φ.source, mvfderiv I ψ x = f x := by
  intro x₀ hx₀
  let F := ℝ × ℝ × (Fin k → ℝ)
  have hfin : Module.finrank ℝ E = Module.finrank ℝ F := by
    simp only [F, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega
  let U : Opens M := ⟨φ.source, φ.open_source⟩
  obtain ⟨cU, hcU_src_eq, hcU_tgt_eq, hcU_app, -, hcU_src, hcU_tgt, hcU_ext, -⟩ :=
    restrictChartToSource hfin hx₀ hφ_src hφ_tgt
  let ψU : U → ℝ := fun x ↦ ψ (x : M)
  have hψU : ContMDiff I 𝓘(ℝ) ∞ ψU := hψ.comp_contMDiff contMDiff_subtype_val fun x ↦ x.2
  let hφ_exp : ContMDiff I 𝓘(ℝ) ∞ (fun x : U ↦ Real.exp (-2 * m * ψU x)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψU)
  let gU := g.restrictOpenTangentSpace U
  let gT := gU.rescale (fun x : U ↦ Real.exp (-2 * m * ψU x)) hφ_exp (fun _ ↦ (Real.exp_pos _).ne')
  let bU : (x : U) → TangentSpace I x →L[ℝ] ℝ :=
    fun x ↦ (b (x : M)).comp (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap
  let bT : (x : U) → TangentSpace I x →L[ℝ] ℝ := fun x ↦ Real.exp (-(1 + m) * ψU x) • bU x
  have hbU_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y (bU y)) := contMDiff_restrictOneForm hb U
  have hbT_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y (bT y)) :=
    (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψU)).smul_section hbU_sm
  have hcU_comp : ∀ z ∈ cU.target, ∀ v : F,
      mfderiv I 𝓘(ℝ, F) φ (cU.symm z : M)
        (tangentSpaceOpenEquiv (I := I) (cU.symm z) (mfderiv 𝓘(ℝ, F) I cU.symm z v)) = v := by
    intro z hz v
    have hinv := (isInvertible_mfderiv_chart_and_symm hcU_src hcU_tgt (cU.map_target hz)).2
    rw [cU.right_inv hz] at hinv
    have h1 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, F)) (J := I)
      (f := φ) (x := cU.symm z) (mfderiv 𝓘(ℝ, F) I cU.symm z v)
    have hcU_eq : (cU : U → F) = φ ∘ (Subtype.val : U → M) := funext hcU_app
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, ← h1, ← hcU_eq]
    exact DFunLike.congr_fun hinv v
  have hbT_coord : ∀ z ∈ cU.target, ∀ ξ : F,
      bT (cU.symm z) (mfderiv 𝓘(ℝ, F) I cU.symm z ξ) = ξ.1 := fun z hz ξ ↦ by
    simp only [bT, bU, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, smul_eq_mul, ψU]
    rw [hb_chart (cU.symm z : M) (cU.symm z).2, hcU_comp z hz ξ, ← mul_assoc, ← Real.exp_add]
    have h0 : -(1 + m) * ψ (cU.symm z : M) + (1 + m) * ψ (cU.symm z : M) = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  have hgT_coord : ∀ z ∈ cU.target, ∀ ξ η : F,
      gT (cU.symm z) (mfderiv 𝓘(ℝ, F) I cU.symm z ξ) (mfderiv 𝓘(ℝ, F) I cU.symm z η) =
        brinkmannBilinForm (H (z.1, z.2.2)) (W (z.1, z.2.2)) (h (z.1, z.2.2)) ξ η :=
    fun z hz ξ η ↦ by
      have hφ_cU : φ (cU.symm z : M) = z := (hcU_app (cU.symm z)).symm.trans (cU.right_inv hz)
      simp only [gT, gU, ContMDiffNondegenerateMetric.rescale_apply,
        ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply, ψU]
      rw [hg_chart (cU.symm z : M) (cU.symm z).2, hcU_comp z hz ξ, hcU_comp z hz η, hφ_cU,
        ← mul_assoc, ← Real.exp_add]
      have h0 : -2 * m * ψ (cU.symm z : M) + 2 * m * ψ (cU.symm z : M) = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
  obtain ⟨-, -, hnullT, hparT⟩ := isParallel_and_null_of_brinkmannChart gT
    gT.isLeviCivitaConnection_leviCivitaConnection hcU_ext H W h hbT_coord hgT_coord
  have hcovU : gU.IsLeviCivitaConnection (restrictCovariantDerivative cov U) :=
    isLeviCivitaConnection_restrict hcov U
  let covTU := (restrictCovariantDerivative cov U).addOneForm
    ((-m) • gU.conformalTwistForm (mvfderiv I ψU))
  have hlcTU : gT.IsLeviCivitaConnection covTU :=
    isLeviCivitaConnection_rescale_neg_two_mul hcovU m hψU (fun _ ↦ rfl)
  have hlc_eq : ∀ (Y : Π y : U, TangentSpace I y) (x : U), MDiffAt (T% Y) x →
      gT.leviCivitaConnection Y x = covTU Y x := fun Y x hY ↦
    ContinuousLinearMap.ext fun v ↦
      gT.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlcTU hY v
  have hparTU : ∀ x : U, covTU.hom (CovariantDerivative.trivial ℝ) bT x = 0 := fun x ↦ by
    rw [← hom_eq_of_covariantDerivative_eq' hlc_eq ((hbT_sm.mdifferentiable (by simp)) x)]
    exact hparT x (hcU_src_eq.symm ▸ trivial)
  have hmkb_dψ : IsMKropinaBerwaldOneForm gU (restrictCovariantDerivative cov U) bU m
      (mvfderiv I ψU) :=
    isMKropinaBerwaldOneForm_of_hom_exp_smul_eq_zero hbU_sm hψU hparTU
  have hmkb_fU := isMKropinaBerwaldOneForm_restrict' hb hmkb U
  have hnull_x₀ : covectorNormSqManifold g b x₀ = 0 := by
    have h0 := hnullT ⟨x₀, hx₀⟩ (hcU_src_eq.symm ▸ trivial)
    rw [ContMDiffNondegenerateMetric.rescale_apply,
      ContMDiffNondegenerateMetric.rescale_sharp] at h0
    have hsh : gU.sharp ⟨x₀, hx₀⟩ (bT ⟨x₀, hx₀⟩) =
        Real.exp (-(1 + m) * ψ x₀) •
          (tangentSpaceOpenEquiv (I := I) ⟨x₀, hx₀⟩).symm (g.sharp x₀ (b x₀)) := by
      rw [eq_comm, gU.eq_sharp_iff]; intro w
      dsimp only [gU, bT, bU, ψU]
      rw [map_smul, smul_apply, smul_eq_mul,
        ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
        ContinuousLinearEquiv.apply_symm_apply, g.apply_sharp_apply]
      rfl
    rw [hsh] at h0
    dsimp only [gU, ψU] at h0
    simp only [map_smul, smul_apply, smul_eq_mul,
      ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
      ContinuousLinearEquiv.apply_symm_apply] at h0
    have hpos : Real.exp (-2 * m * ψ x₀) * ((Real.exp (-2 * m * ψ x₀))⁻¹ *
        ((Real.exp (-2 * m * ψ x₀))⁻¹ * (Real.exp (-(1 + m) * ψ x₀) *
          Real.exp (-(1 + m) * ψ x₀)))) ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero (inv_ne_zero (Real.exp_pos _).ne')
        (mul_ne_zero (inv_ne_zero (Real.exp_pos _).ne')
          (mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne')))
    have h0' : Real.exp (-2 * m * ψ x₀) * ((Real.exp (-2 * m * ψ x₀))⁻¹ *
        ((Real.exp (-2 * m * ψ x₀))⁻¹ * (Real.exp (-(1 + m) * ψ x₀) *
          Real.exp (-(1 + m) * ψ x₀)))) * covectorNormSqManifold g b x₀ = 0 := by
      rw [covectorNormSqManifold_apply, ← h0]; ring
    exact (mul_eq_zero.mp h0').resolve_left hpos
  obtain ⟨v₀, hv₀⟩ := hA.isConicSubbundle.exists_mem_fiber x₀
  have hm1 : m ≠ 1 := hA.mKropinaMetric_ne_one_of_null (by omega) hv₀
    (hdom _ hv₀).1 (hdom _ hv₀).2 hnull_x₀
  have hbU₀ : ∀ x : U, bU x ≠ 0 := fun x h0 ↦ hb₀ (x : M) (ContinuousLinearMap.ext fun w ↦ by
    have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦
      L ((tangentSpaceOpenEquiv (I := I) x).symm w)) h0
    simp only [bU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, zero_apply] at h1
    exact h1)
  have heq_f : mvfderiv I ψU =
      fun y : U ↦ (f (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap :=
    hmkb_dψ.eq_of_isMKropinaBerwaldOneForm (by omega) hm hbU₀ (fun _ ↦ Or.inl hm1) hmkb_fU
  ext u
  have h1 := congrArg (fun L : TangentSpace I (⟨x₀, hx₀⟩ : U) →L[ℝ] ℝ ↦
    L ((tangentSpaceOpenEquiv (I := I) (⟨x₀, hx₀⟩ : U)).symm u)) (congrFun heq_f ⟨x₀, hx₀⟩)
  have h2 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ)) (f := ψ)
    (x := (⟨x₀, hx₀⟩ : U)) ((tangentSpaceOpenEquiv (I := I) (⟨x₀, hx₀⟩ : U)).symm u)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h1
  have h3 : mvfderiv I ψU ⟨x₀, hx₀⟩ ((tangentSpaceOpenEquiv (I := I) (⟨x₀, hx₀⟩ : U)).symm u) =
      mvfderiv I ψ x₀ u := by
    change mfderiv I 𝓘(ℝ) (ψ ∘ (Subtype.val : U → M)) ⟨x₀, hx₀⟩ _ = _
    rw [h2]
    have hu : (tangentSpaceOpenEquiv (I := I) (⟨x₀, hx₀⟩ : U))
        ((tangentSpaceOpenEquiv (I := I) (⟨x₀, hx₀⟩ : U)).symm u) = u :=
      ContinuousLinearEquiv.apply_symm_apply _ u
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hu
    rw [hu]
    rfl
  exact h3.symm.trans h1

end ConformalRestrictHelpers

/-! ### 2. Proposition 12: Null `1`-Form Metrization Classification -/

section Proposition12

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Proposition 12 (`prop:null_metrization_classification`, explicit form and metrization)**:
in a conformal Brinkmann coordinate chart `(φ, ψ, H, W, h)` on `U := ⟨φ.source, φ.open_source⟩`,
the Finsler metric `F` takes the `ψ`-independent form
`|brinkmannBilinForm (H ...) (W ...) (h ...) (dφ y) (dφ y)|^((1 + m)/2) * ((dφ y).1)^(-m)`
(Eq. (27)), and the unrescaled Brinkmann metric `ã = e^{-2mψ} g|_U` locally metrizes `F` on `U`
(its Levi-Civita connection coincides with `restrictCovariantDerivative cov' U`). -/
theorem prop12_null_metrization_explicit [I.Boundaryless]
    {k : ℕ} (hdim : Module.finrank ℝ E = k + 2) (hk : 0 < k) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A (mKropinaMetric g b m) cov')
    {φ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ))}
    (hφ_src : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ φ φ.source)
    (hφ_tgt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ φ.symm φ.target)
    {ψ : M → ℝ} (hψ : ContMDiffOn I 𝓘(ℝ) ∞ ψ φ.source)
    {H : ℝ × (Fin k → ℝ) → ℝ}
    {W : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ}
    {h : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ}
    (hg_chart : ∀ x ∈ φ.source, ∀ u₁ u₂ : TangentSpace I x,
      g x u₁ u₂ = Real.exp (2 * m * ψ x) *
        brinkmannBilinForm (H ((φ x).1, (φ x).2.2))
          (W ((φ x).1, (φ x).2.2)) (h ((φ x).1, (φ x).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₁)
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₂))
    (hb_chart : ∀ x ∈ φ.source, ∀ u : TangentSpace I x,
      b x u = Real.exp ((1 + m) * ψ x) *
        (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u).1) :
    let U : Opens M := ⟨φ.source, φ.open_source⟩
    let hψU : ContMDiff I 𝓘(ℝ) ∞ (fun x : U ↦ ψ (x : M)) :=
      hψ.comp_contMDiff contMDiff_subtype_val fun x ↦ x.2
    let hφ_exp : ContMDiff I 𝓘(ℝ) ∞ (fun x : U ↦ Real.exp (-2 * m * ψ (x : M))) :=
      Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψU)
    let gT := (g.restrictOpenTangentSpace U).rescale
      (fun x : U ↦ Real.exp (-2 * m * ψ (x : M))) hφ_exp (fun _ ↦ (Real.exp_pos _).ne')
    (∀ p ∈ A, p.proj ∈ φ.source →
      mKropinaMetric g b m p =
        |brinkmannBilinForm (H ((φ p.proj).1, (φ p.proj).2.2))
          (W ((φ p.proj).1, (φ p.proj).2.2)) (h ((φ p.proj).1, (φ p.proj).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ p.proj p.snd)
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ p.proj p.snd)| ^ ((1 + m) / 2) *
          ((mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ p.proj p.snd).1) ^ (-m)) ∧
    (∀ (x : U) (u₁ u₂ : TangentSpace I x),
      gT x u₁ u₂ =
        brinkmannBilinForm (H ((φ (x : M)).1, (φ (x : M)).2.2))
          (W ((φ (x : M)).1, (φ (x : M)).2.2)) (h ((φ (x : M)).1, (φ (x : M)).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ (x : M) (tangentSpaceOpenEquiv (I := I) x u₁))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ (x : M) (tangentSpaceOpenEquiv (I := I) x u₂))) ∧
    gT.IsLeviCivitaConnection (restrictCovariantDerivative cov' U) ∧
    (∀ (Y : Π y : U, TangentSpace I y) (x : U), MDiffAt (T% Y) x →
      gT.leviCivitaConnection Y x = restrictCovariantDerivative cov' U Y x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro U hψU hφ_exp gT
  obtain ⟨f, hmkb, -, -, -, hcov'_eq⟩ :=
    existsUnique_isMKropinaBerwaldOneForm_of_isBerwaldConnection (by omega) hm hcov hb hb₀ hA hdom
      hcov'
  have hdψ_M := mvfderiv_eq_of_conformalBrinkmannChart hdim hk hm hcov hb hb₀ hmkb hA hdom
    hφ_src hφ_tgt hψ hg_chart hb_chart
  let gU := g.restrictOpenTangentSpace U
  let covU := restrictCovariantDerivative cov U
  let fU : (y : U) → TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (f (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap
  have hdψU : ∀ x : U, mvfderiv I (fun y : U ↦ ψ (y : M)) x = fU x := fun x ↦ by
    ext v
    have h1 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ)) (f := ψ) (x := x) v
    simp only [fU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply, ← hdψ_M (x : M) x.2]
    exact h1
  let covTU := covU.addOneForm ((-m) • gU.conformalTwistForm fU)
  have hlcTU : gT.IsLeviCivitaConnection covTU :=
    isLeviCivitaConnection_rescale_neg_two_mul (isLeviCivitaConnection_restrict hcov U) m
      hψU hdψU
  have hcov'U_eq : ∀ (Y : Π y : U, TangentSpace I y) (x : U), MDiffAt (T% Y) x →
      restrictCovariantDerivative cov' U Y x = covTU Y x :=
    restrictCovariantDerivative_conformalTwist_eq hcov'_eq U
  have hlc_cov'U : gT.IsLeviCivitaConnection (restrictCovariantDerivative cov' U) :=
    isLeviCivitaConnection_of_covariantDerivative_eq hlcTU
      (restrictCovariantDerivative_torsion_eq_zero ((isBerwaldConnection_iff I).1 hcov').1 U)
      (fun Y x hY ↦ (hcov'U_eq Y x hY).symm)
  refine ⟨fun p hp hpx ↦ ?_, fun x u₁ u₂ ↦ ?_, hlc_cov'U, fun Y x hY ↦
    ContinuousLinearMap.ext fun v ↦
      gT.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc_cov'U hY v⟩
  · rw [mKropinaMetric_apply, manifoldAlpha_apply, manifoldBeta_apply,
      hg_chart p.proj hpx p.snd p.snd, hb_chart p.proj hpx p.snd]
    set B := brinkmannBilinForm (H ((φ p.proj).1, (φ p.proj).2.2))
      (W ((φ p.proj).1, (φ p.proj).2.2)) (h ((φ p.proj).1, (φ p.proj).2.2))
      (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ p.proj p.snd)
      (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ p.proj p.snd)
    set u1 := (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ p.proj p.snd).1
    have hb_pos : 0 < Real.exp ((1 + m) * ψ p.proj) * u1 := by
      rw [← hb_chart p.proj hpx p.snd]; exact (hdom p hp).2
    have hu1_pos : 0 < u1 := pos_of_mul_pos_right hb_pos (Real.exp_pos _).le
    have hsq : Real.sqrt (Real.exp (2 * m * ψ p.proj)) = Real.exp (m * ψ p.proj) := by
      rw [← Real.exp_half]; congr 1; ring
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.sqrt_mul (Real.exp_pos _).le, hsq,
      Real.mul_rpow (Real.exp_pos _).le (Real.sqrt_nonneg _),
      Real.mul_rpow (Real.exp_pos _).le hu1_pos.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg B),
      ← Real.exp_mul, ← Real.exp_mul]
    have hexp_cancel : Real.exp (m * ψ p.proj * (1 + m)) *
        Real.exp ((1 + m) * ψ p.proj * -m) = 1 := by
      rw [← Real.exp_add]
      have h0 : m * ψ p.proj * (1 + m) + (1 + m) * ψ p.proj * -m = 0 := by ring
      rw [h0, Real.exp_zero]
    have hpow_eq : (1 / 2 : ℝ) * (1 + m) = (1 + m) / 2 := by ring
    rw [hpow_eq]
    calc
      Real.exp (m * ψ p.proj * (1 + m)) * |B| ^ ((1 + m) / 2) *
          (Real.exp ((1 + m) * ψ p.proj * -m) * u1 ^ (-m))
        = (Real.exp (m * ψ p.proj * (1 + m)) * Real.exp ((1 + m) * ψ p.proj * -m)) *
            (|B| ^ ((1 + m) / 2) * u1 ^ (-m)) := by ring
      _ = |B| ^ ((1 + m) / 2) * u1 ^ (-m) := by rw [hexp_cancel, one_mul]
  · simp only [gT, ContMDiffNondegenerateMetric.rescale_apply,
      ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]
    rw [hg_chart (x : M) x.2, ← mul_assoc, ← Real.exp_add]
    have h0 : -2 * m * ψ (x : M) + 2 * m * ψ (x : M) = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]

/-- **Proposition 12 (`prop:null_metrization_classification`, equivalence)**: for a Berwald
`m`-Kropina space (`dim M = k + 2 > 2`, `m ≠ 0`, nowhere-vanishing null `1`-form `b`), `F` is
locally metrizable if and only if around every point `p₀ : M` there exist smooth coordinates
`φ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ))`, a locally defined smooth function `ψ`, and
smooth `v`-independent Brinkmann data `(H, W, h)` (with `h` symmetric and nondegenerate) such that
`g = e^{2mψ} (-2 du dv + H du² + 2 W du dx + h dx²)` and `b = e^{(1+m)ψ} du` on `φ.source`
(Eqs. (25)–(26)). -/
theorem prop12_null_metrization_classification [I.Boundaryless]
    {k : ℕ} (hdim : Module.finrank ℝ E = k + 2) (hk : 0 < k) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hnull : ∀ x : M, covectorNormSqManifold g b x = 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    (hB : IsBerwaldMetric I A (mKropinaMetric g b m)) :
    IsLocallyMetrizableBerwald I A (mKropinaMetric g b m) ↔
      ∀ p₀ : M,
        ∃ (φ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin k → ℝ)))
          (ψ : M → ℝ)
          (H : ℝ × (Fin k → ℝ) → ℝ)
          (W : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ)
          (h : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ),
          p₀ ∈ φ.source ∧
          ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) ∞ φ φ.source ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I ∞ φ.symm φ.target ∧
          ContMDiffOn I 𝓘(ℝ) ∞ ψ φ.source ∧
          ContDiffOn ℝ ∞ H ((fun z : ℝ × ℝ × (Fin k → ℝ) ↦ (z.1, z.2.2)) '' φ.target) ∧
          ContDiffOn ℝ ∞ W ((fun z : ℝ × ℝ × (Fin k → ℝ) ↦ (z.1, z.2.2)) '' φ.target) ∧
          ContDiffOn ℝ ∞ h ((fun z : ℝ × ℝ × (Fin k → ℝ) ↦ (z.1, z.2.2)) '' φ.target) ∧
          (∀ p ∈ (fun z : ℝ × ℝ × (Fin k → ℝ) ↦ (z.1, z.2.2)) '' φ.target,
            (h p).toBilinForm.IsSymm ∧ (h p).toBilinForm.Nondegenerate) ∧
          (∀ x ∈ φ.source, ∀ u₁ u₂ : TangentSpace I x,
            g x u₁ u₂ = Real.exp (2 * m * ψ x) *
              brinkmannBilinForm (H ((φ x).1, (φ x).2.2))
                (W ((φ x).1, (φ x).2.2)) (h ((φ x).1, (φ x).2.2))
                (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₁)
                (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₂)) ∧
          (∀ x ∈ φ.source, ∀ u : TangentSpace I x,
            b x u = Real.exp ((1 + m) * ψ x) *
              (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u).1) := by
  classical
  obtain ⟨cov', hcov'_sm, hcov'⟩ := (isBerwaldMetric_iff I).1 hB
  let _ := hcov'_sm
  obtain ⟨f, hmkb, -, -, -, -⟩ :=
    existsUnique_isMKropinaBerwaldOneForm_of_isBerwaldConnection (by omega) hm hcov hb hb₀ hA hdom
      hcov'
  constructor
  · intro hloc p₀
    obtain ⟨U, hp₀U, ψU, hψU, -, -, hbT_par, -, -⟩ :=
      theorem7_localMetrizability_explicit (by omega) hm hcov hb hb₀ hmkb hA hdom hcov' hloc p₀
    let hφ_exp : ContMDiff I 𝓘(ℝ) ∞ (fun x : U ↦ Real.exp (-2 * m * ψU x)) :=
      Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψU)
    let gU := g.restrictOpenTangentSpace U
    let gT := gU.rescale (fun x : U ↦ Real.exp (-2 * m * ψU x)) hφ_exp
      (fun _ ↦ (Real.exp_pos _).ne')
    let bU : (x : U) → TangentSpace I x →L[ℝ] ℝ :=
      fun x ↦ (b (x : M)).comp (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap
    let bT : (x : U) → TangentSpace I x →L[ℝ] ℝ := fun x ↦ Real.exp (-(1 + m) * ψU x) • bU x
    have hbT_sm : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y (bT y)) Set.univ :=
      ((Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψU)).smul_section
        (contMDiff_restrictOneForm hb U)).contMDiffOn
    have hbT_ne : bT ⟨p₀, hp₀U⟩ ≠ 0 := fun h0 ↦ hb₀ p₀ (ContinuousLinearMap.ext fun w ↦ by
      have h1 := congrArg (fun L : TangentSpace I (⟨p₀, hp₀U⟩ : U) →L[ℝ] ℝ ↦
        L ((tangentSpaceOpenEquiv (I := I) (⟨p₀, hp₀U⟩ : U)).symm w)) h0
      simp only [bT, bU, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul,
        zero_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne')
    have hbT_null : ∀ y ∈ (Set.univ : Set U), gT y (gT.sharp y (bT y)) (gT.sharp y (bT y)) = 0 := by
      intro y _
      rw [ContMDiffNondegenerateMetric.rescale_apply, ContMDiffNondegenerateMetric.rescale_sharp]
      have hsh : gU.sharp y (bT y) = Real.exp (-(1 + m) * ψU y) •
          (tangentSpaceOpenEquiv (I := I) y).symm (g.sharp (y : M) (b (y : M))) := by
        rw [eq_comm, gU.eq_sharp_iff]; intro w
        dsimp only [gU, bT, bU]
        rw [map_smul, smul_apply, smul_eq_mul,
          ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
          ContinuousLinearEquiv.apply_symm_apply, g.apply_sharp_apply]
        rfl
      rw [hsh]
      dsimp only [gU]
      simp only [map_smul, smul_apply, smul_eq_mul,
        ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      rw [← covectorNormSqManifold_apply, hnull (y : M)]
      ring
    obtain ⟨r, cU, H, W, h, hr, -, hcU_src, hcU_tgt, hp₀c, -, hcU_tgt_eq, -, hH_cd, hW_cd, hh_cd,
      hh_symm_nd, hbT_coord, hgT_coord⟩ :=
      exists_brinkmannChart_of_parallel_null_oneForm hdim gT
        gT.isLeviCivitaConnection_leviCivitaConnection isOpen_univ (Set.mem_univ ⟨p₀, hp₀U⟩)
        hbT_sm hbT_ne (fun y _ ↦ hbT_par y) hbT_null
    obtain ⟨φ, hφ_src_eq, hφ_tgt_eq, hφ_app, hφ_symm_app, hφ_src, hφ_tgt, hφ_df⟩ :=
      liftChartFromOpen hcU_src hcU_tgt
    let ψ : M → ℝ := fun x ↦ if hx : x ∈ U then ψU ⟨x, hx⟩ else 0
    have hψ_on : ContMDiffOn I 𝓘(ℝ) ∞ ψ φ.source := by
      rw [hφ_src_eq]
      rintro x ⟨y, _, rfl⟩
      have hext : ContMDiffAt I 𝓘(ℝ) ∞ (Subtype.val.extend ψU (fun _ ↦ (0 : ℝ))) (y : M) :=
        (hψU y).extend_subtypeVal (fun _ ↦ (0 : ℝ))
      refine (hext.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [U.isOpen.mem_nhds y.2] with z hz
      change ψ z = Subtype.val.extend ψU (fun _ ↦ (0 : ℝ)) (⟨z, hz⟩ : U)
      dsimp only [ψ]
      rw [dite_eq_left (show z ∈ U from hz),
        Subtype.val_injective.extend_apply ψU (fun _ ↦ (0 : ℝ)) ⟨z, hz⟩]
    have himg : (fun z : ℝ × ℝ × (Fin k → ℝ) ↦ (z.1, z.2.2)) '' φ.target =
        Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin k → ℝ) r := by
      rw [hφ_tgt_eq, hcU_tgt_eq]
      ext p; constructor
      · rintro ⟨z, hz, rfl⟩
        have hz' := (mem_ball_prod_iff (0 : ℝ × ℝ × (Fin k → ℝ)) z r).1 hz
        simp only [Prod.fst_zero, zero_sub, zero_add] at hz'
        exact ⟨hz'.1, hz'.2.2⟩
      · rintro ⟨hu, hx⟩
        refine ⟨(p.1, 0, p.2), (mem_ball_prod_iff (0 : ℝ × ℝ × (Fin k → ℝ)) (p.1, 0, p.2) r).2
          ?_, rfl⟩
        simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add, Set.mem_Ioo]
        exact ⟨hu, ⟨neg_lt_zero.2 hr, hr⟩, hx⟩
    refine ⟨φ, ψ, H, W, h, hφ_src_eq.symm ▸ ⟨⟨p₀, hp₀U⟩, hp₀c, rfl⟩, hφ_src, hφ_tgt, hψ_on,
      himg ▸ hH_cd, himg ▸ hW_cd, himg ▸ hh_cd, himg ▸ hh_symm_nd, fun x hx u₁ u₂ ↦ ?_,
      fun x hx u ↦ ?_⟩
    · let z := φ x
      have hz_ball : z ∈ Metric.ball (0 : ℝ × ℝ × (Fin k → ℝ)) r :=
        hcU_tgt_eq ▸ hφ_tgt_eq ▸ φ.map_source hx
      have hinv := (isInvertible_mfderiv_chart_and_symm hφ_src hφ_tgt hx).1
      let ξ₁ := mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₁
      let ξ₂ := mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u₂
      have hu₁ : mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I φ.symm z ξ₁ = u₁ :=
        DFunLike.congr_fun hinv u₁
      have hu₂ : mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I φ.symm z ξ₂ = u₂ :=
        DFunLike.congr_fun hinv u₂
      have hgT := hgT_coord z hz_ball ξ₁ ξ₂
      have hcz : (cU.symm z : M) = x := by
        rw [← hφ_symm_app z (hcU_tgt_eq.symm ▸ hz_ball)]; exact φ.left_inv hx
      have hψz : ψU (cU.symm z) = ψ x := by
        dsimp only [ψ]; rw [dite_eq_left (show x ∈ U from hcz ▸ (cU.symm z).2)]
        congr 1; exact Subtype.ext hcz
      simp only [gT, gU, ContMDiffNondegenerateMetric.rescale_apply,
        ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply] at hgT
      have htr : ∀ (y : M), y = x → ∀ (v₁ v₂ : TangentSpace I y),
          (show TangentSpace I x from v₁) = u₁ → (show TangentSpace I x from v₂) = u₂ →
          g y v₁ v₂ = g x u₁ u₂ := by
        rintro y rfl v₁ v₂ rfl rfl; rfl
      have hvg : g (cU.symm z : M)
            (tangentSpaceOpenEquiv (I := I) (cU.symm z)
              (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I cU.symm z ξ₁))
            (tangentSpaceOpenEquiv (I := I) (cU.symm z)
              (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I cU.symm z ξ₂)) = g x u₁ u₂ :=
        htr (cU.symm z : M) hcz _ _
          ((hφ_df z (hcU_tgt_eq.symm ▸ hz_ball) ξ₁).symm.trans hu₁)
          ((hφ_df z (hcU_tgt_eq.symm ▸ hz_ball) ξ₂).symm.trans hu₂)
      have hg_eq : Real.exp (-2 * m * ψ x) * g x u₁ u₂ =
          brinkmannBilinForm (H ((φ x).1, (φ x).2.2)) (W ((φ x).1, (φ x).2.2))
            (h ((φ x).1, (φ x).2.2)) ξ₁ ξ₂ := by
        simpa only [hψz, hvg] using hgT
      rw [← hg_eq, ← mul_assoc, ← Real.exp_add]
      have h0 : 2 * m * ψ x + -2 * m * ψ x = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    · let z := φ x
      have hz_ball : z ∈ Metric.ball (0 : ℝ × ℝ × (Fin k → ℝ)) r :=
        hcU_tgt_eq ▸ hφ_tgt_eq ▸ φ.map_source hx
      have hinv := (isInvertible_mfderiv_chart_and_symm hφ_src hφ_tgt hx).1
      let ξ := mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) φ x u
      have hu : mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I φ.symm z ξ = u :=
        DFunLike.congr_fun hinv u
      have hbT := hbT_coord z hz_ball ξ
      have hcz : (cU.symm z : M) = x := by
        rw [← hφ_symm_app z (hcU_tgt_eq.symm ▸ hz_ball)]; exact φ.left_inv hx
      have hψz : ψU (cU.symm z) = ψ x := by
        dsimp only [ψ]; rw [dite_eq_left (show x ∈ U from hcz ▸ (cU.symm z).2)]
        congr 1; exact Subtype.ext hcz
      simp only [bT, bU, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, smul_eq_mul] at hbT
      have htr : ∀ (y : M), y = x → ∀ (v : TangentSpace I y),
          (show TangentSpace I x from v) = u → b y v = b x u := by
        rintro y rfl v rfl; rfl
      have hvb : b (cU.symm z : M)
            (tangentSpaceOpenEquiv (I := I) (cU.symm z)
              (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin k → ℝ)) I cU.symm z ξ)) = b x u :=
        htr (cU.symm z : M) hcz _ ((hφ_df z (hcU_tgt_eq.symm ▸ hz_ball) ξ).symm.trans hu)
      have hb_eq : Real.exp (-(1 + m) * ψ x) * b x u = ξ.1 := by
        simpa only [hψz, hvb] using hbT
      rw [← hb_eq, ← mul_assoc, ← Real.exp_add]
      have h0 : (1 + m) * ψ x + -(1 + m) * ψ x = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
  · intro hcharts
    refine (isLocallyMetrizableBerwald_iff_of_isBerwaldConnection hA hcov').2
      (isLocallyMetrizableConnection_iff.2 fun p₀ ↦ ?_)
    obtain ⟨φ, ψ, H, W, h, hp₀, hφ_src, hφ_tgt, hψ, -, -, -, -, hg_chart, hb_chart⟩ := hcharts p₀
    have hexpl := prop12_null_metrization_explicit hdim hk hm hcov hb hb₀ hA hdom hcov'
      hφ_src hφ_tgt hψ hg_chart hb_chart
    exact ⟨⟨φ.source, φ.open_source⟩, hp₀, _, hexpl.2.2.1⟩

end Proposition12

end Papers.arxiv_2407_00094

end
