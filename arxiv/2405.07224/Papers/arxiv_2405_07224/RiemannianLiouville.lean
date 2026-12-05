module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Flow
public import Papers.arxiv_2405_07224.Liouville
public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic


/-!
# Repaired Riemannian Liouville Theorem and Volume Preservation on `WithMetric`

This module transports coordinate Riemannian Liouville and volume-conservation theorems onto
`TauCeti.WithMetric g` over an open domain `U : TopologicalSpace.Opens F` in any finite-dimensional
real normed space `F`:

- `riemannianVolume_withMetric_eq_lintegral_equivFun` and
  `setIntegral_riemannianVolume_withMetric_eq_integral_equivFun`: exact coordinate formulas for
  `TauCeti.riemannianVolume` relative to any basis `e : Module.Basis κ ℝ F`.
- `riemannianLiouville_withMetric`: repaired Riemannian Liouville theorem
  (`App-Geometry.tex:254-256`) expressing the time derivative of `TauCeti.riemannianVolume` along
  a $C^2$ flow as the integral of `TauCeti.Manifold.divergence` against `TauCeti.riemannianVolume`.
- `measurePreserving_of_coordDivBasis_eq_zero`: `MeasurePreserving` conservation of
  `TauCeti.riemannianVolume` for Riemannian divergence-free flows
  (`eq:zero-riemannian-divergence-volume-conservation`).
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open MeasureTheory Riemannian.Tensor Set
open scoped ContDiff Manifold Matrix Topology

section ChartVolumeCoordinates

private theorem chartAt_withMetric_opens_source_eq_univ {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (α : TauCeti.WithMetric g) :
    (chartAt F α).source = Set.univ := by
  ext z
  rw [TauCeti.WithMetric.mem_chartAt_source_iff, TopologicalSpace.Opens.chartAt_eq,
    chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr_source]
  simp

private theorem extChartAt_withMetric_opens_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (α z : TauCeti.WithMetric g) :
    extChartAt 𝓘(ℝ, F) α z = z.ofWithMetric.1 := by
  rw [TauCeti.WithMetric.extChartAt_apply]
  change (chartAt F α.ofWithMetric) z.ofWithMetric = z.ofWithMetric.1
  rw [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  rfl

private theorem extChartAt_withMetric_opens_symm_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (α : TauCeti.WithMetric g) {x : F} (hx : x ∈ (U : Set F)) :
    ((extChartAt 𝓘(ℝ, F) α).symm x).ofWithMetric.1 = x := by
  let z : TauCeti.WithMetric g := TauCeti.WithMetric.toWithMetric g ⟨x, hx⟩
  have hmem : z ∈ (extChartAt 𝓘(ℝ, F) α).source := by
    rw [extChartAt_source, chartAt_withMetric_opens_source_eq_univ]
    trivial
  have hz_eq : extChartAt 𝓘(ℝ, F) α z = x := by
    rw [extChartAt_withMetric_opens_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  calc ((extChartAt 𝓘(ℝ, F) α).symm x).ofWithMetric.1
      = ((extChartAt 𝓘(ℝ, F) α).symm (extChartAt 𝓘(ℝ, F) α z)).ofWithMetric.1 := by rw [hz_eq]
    _ = z.ofWithMetric.1 := by rw [(extChartAt 𝓘(ℝ, F) α).left_inv hmem]
    _ = x := rfl

private theorem measure_map_equivFun_addHaar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℝ F) :
    have _ : FiniteDimensional ℝ F := e.finiteDimensional_of_finite
    Measure.map e.equivFunL e.addHaar = (volume : Measure (κ → ℝ)) := by
  classical
  have _ : FiniteDimensional ℝ F := e.finiteDimensional_of_finite
  have hmap : e.map e.equivFunL.toLinearEquiv = Pi.basisFun ℝ κ := by
    ext k j
    by_cases hkj : k = j <;> simp [Pi.basisFun_apply, hkj]
  rw [Module.Basis.map_addHaar, hmap, Module.Basis.addHaar_def,
    Module.Basis.parallelepiped_basisFun, MeasureTheory.addHaarMeasure_eq_volume_pi]

private theorem addHaar_finBasis_eq_smul_basis {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ F) :
    let b := Module.finBasis ℝ F
    let eFin := e.reindex (e.indexEquiv b)
    (Module.finBasis ℝ F).addHaar = (|(eFin.toMatrix b).det|⁻¹).toNNReal • e.addHaar := by
  classical
  intro b eFin
  have hdet_eq : eFin.det b = (eFin.toMatrix b).det := Module.Basis.det_apply eFin b
  have hd : eFin.det b ≠ 0 := (eFin.isUnit_det b).ne_zero
  rw [← e.addHaar_reindex (e.indexEquiv b)]
  change b.addHaar = (|eFin.det b|⁻¹).toNNReal • eFin.addHaar
  rw [Module.Basis.addHaar_eq_iff, smul_apply, Module.Basis.coe_parallelepiped,
    Measure.addHaar_parallelepiped, ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal.eq_1,
    ← ENNReal.ofReal_mul (by positivity)]
  simp [hd]

private theorem symmL_opens_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens F} (x y : U) (v : F) :
    ((trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) x).symmL ℝ y v : F) = v := by
  have hy : y ∈ (chartAt F x).source := by
    rw [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq,
      OpenPartialHomeomorph.subtypeRestr_source]
    trivial
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  change ((tangentBundleCore 𝓘(ℝ, F) U).coordChange (achart F x) (achart F y) y) v = v
  rw [tangentBundleCore_coordChange_achart]
  have heq : (extChartAt 𝓘(ℝ, F) y ∘ (extChartAt 𝓘(ℝ, F) x).symm) =ᶠ[𝓝 (y : F)] id := by
    filter_upwards [U.2.mem_nhds y.2] with u hu
    let w : U := ⟨u, hu⟩
    have hmem : w ∈ (extChartAt 𝓘(ℝ, F) x).source := by
      rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq,
        OpenPartialHomeomorph.subtypeRestr_source]
      trivial
    have hleft : (extChartAt 𝓘(ℝ, F) x).symm u = w := by
      conv_lhs => rw [show u = extChartAt 𝓘(ℝ, F) x w from rfl]
      exact (extChartAt 𝓘(ℝ, F) x).left_inv hmem
    simp only [Function.comp_apply, hleft, id_eq]
    rfl
  have hpt : (extChartAt 𝓘(ℝ, F) x) y = (y : F) := rfl
  rw [hpt, heq.fderivWithin_eq_of_nhds, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    fderiv_id]
  rfl

private theorem chartVolumeDensity_eq_abs_det_mul_sqrt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis κ ℝ F) {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    {G : F → Matrix κ κ ℝ}
    (hg : ∀ (y : U) (v w : TangentSpace 𝓘(ℝ, F) y),
      g.inner y v w = ∑ p : κ, ∑ q : κ, G y.1 p q * e.repr v p * e.repr w q)
    (α z : TauCeti.WithMetric g) :
    let b := Module.finBasis ℝ F
    let eFin := e.reindex (e.indexEquiv b)
    TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) α z =
      |(eFin.toMatrix b).det| * Real.sqrt (G z.ofWithMetric.1).det := by
  intro b eFin
  let σ : κ ≃ Fin (Module.finrank ℝ F) := e.indexEquiv b
  let C : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ := eFin.toMatrix b
  let Gfin : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ :=
    (G z.ofWithMetric.1).reindex σ σ
  have hgram : chartGramMatrix (I := 𝓘(ℝ, F)) α z = Cᵀ * Gfin * C := by
    ext i j
    rw [chartGramMatrix_apply, TauCeti.WithMetric.inner_def, hg z.ofWithMetric]
    have hmf (k : Fin (Module.finrank ℝ F)) :
        ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) TauCeti.WithMetric.ofWithMetric z
            (chartLocalFrame (I := 𝓘(ℝ, F)) α k z) :
            TangentSpace 𝓘(ℝ, F) z.ofWithMetric) : F) = b k := by
      rw [TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame α z k,
        chartLocalFrame_eq_symmL (I := 𝓘(ℝ, F)) α.ofWithMetric z.ofWithMetric k]
      exact symmL_opens_apply α.ofWithMetric z.ofWithMetric (b k)
    change (∑ p : κ, ∑ q : κ, G z.ofWithMetric.1 p q *
        e.repr ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) TauCeti.WithMetric.ofWithMetric z
          (chartLocalFrame (I := 𝓘(ℝ, F)) α i z) :
          TangentSpace 𝓘(ℝ, F) z.ofWithMetric) : F) p *
        e.repr ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) TauCeti.WithMetric.ofWithMetric z
          (chartLocalFrame (I := 𝓘(ℝ, F)) α j z) :
          TangentSpace 𝓘(ℝ, F) z.ofWithMetric) : F) q) = _
    rw [hmf i, hmf j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Gfin,
      Matrix.reindex_apply, Matrix.submatrix_apply, C, Module.Basis.toMatrix, eFin,
      Module.Basis.repr_reindex_apply]
    rw [Fintype.sum_equiv σ (fun p ↦ ∑ q : κ, G z.ofWithMetric.1 p q * e.repr (b i) p *
      e.repr (b j) q) (fun p ↦ ∑ q : Fin (Module.finrank ℝ F),
      (G z.ofWithMetric.1 (σ.symm p) (σ.symm q) *
        e.repr (b i) (σ.symm p) * e.repr (b j) (σ.symm q)))]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    · intro p; exact Fintype.sum_equiv σ _ _ fun q ↦ by simp
  have hGfin_det : Gfin.det = (G z.ofWithMetric.1).det := Matrix.det_reindex_self σ _
  rw [TauCeti.chartVolumeDensity_def, hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    hGfin_det, show C.det * (G z.ofWithMetric.1).det * C.det =
      C.det ^ 2 * (G z.ofWithMetric.1).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- **Riemannian volume on `TauCeti.WithMetric g` in coordinates of `e`**:
for any measurable set $s \subseteq \mathrm{WithMetric}(g)$, its Riemannian volume equals
the Lebesgue integral of $\sqrt{\det G}$ over the coordinate image $e.\mathrm{equivFun}(s)$. -/
theorem riemannianVolume_withMetric_eq_lintegral_equivFun {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    {G : F → Matrix κ κ ℝ}
    (hg : ∀ (y : U) (v w : TangentSpace 𝓘(ℝ, F) y),
      g.inner y v w = ∑ p : κ, ∑ q : κ, G y.1 p q * e.repr v p * e.repr w q)
    {s : Set (TauCeti.WithMetric g)} (hs : MeasurableSet s) :
    TauCeti.riemannianVolume 𝓘(ℝ, F) (TauCeti.WithMetric g) s =
      ∫⁻ y in ((fun z : TauCeti.WithMetric g ↦ e.equivFun z.ofWithMetric.1) '' s),
        ENNReal.ofReal (Real.sqrt (G (e.equivFun.symm y)).det) ∂volume := by
  obtain rfl : ‹MeasurableSpace F› = TauCeti.extChartAtMeasurableSpaceE :=
    BorelSpace.measurable_eq
  let _ : MeasurableSpace F := TauCeti.extChartAtMeasurableSpaceE
  by_cases hne : Nonempty (TauCeti.WithMetric g)
  swap
  · have _ : IsEmpty (TauCeti.WithMetric g) := not_nonempty_iff.mp hne
    have hs_empty : s = ∅ := Set.eq_empty_of_isEmpty s
    subst hs_empty
    simp
  obtain ⟨α⟩ := hne
  have hsub : s ⊆ (chartAt F α).source := by
    rw [chartAt_withMetric_opens_source_eq_univ]; exact subset_univ s
  let b := Module.finBasis ℝ F
  let eFin := e.reindex (e.indexEquiv b)
  let C := eFin.toMatrix b
  have hC_ne : |C.det| ≠ 0 := by
    have hdet_eq : eFin.det b = C.det := Module.Basis.det_apply eFin b
    exact abs_ne_zero.mpr (hdet_eq ▸ (eFin.isUnit_det b).ne_zero)
  have him_chart : extChartAt 𝓘(ℝ, F) α '' s =
      (fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) '' s := by
    ext x
    constructor <;> rintro ⟨z, hz, rfl⟩
    · exact ⟨z, hz, (extChartAt_withMetric_opens_apply α z).symm⟩
    · exact ⟨z, hz, extChartAt_withMetric_opens_apply α z⟩
  have hemb_with :
      MeasurableEmbedding (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → U) := by
    rw [← TauCeti.WithMetric.coe_homeomorph g]
    exact (TauCeti.WithMetric.homeomorph g).measurableEmbedding
  have hemb_U : MeasurableEmbedding (fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) :=
    U.2.isOpenEmbedding_subtypeVal.measurableEmbedding.comp hemb_with
  have hdens_eq :
      (∫⁻ w in extChartAt 𝓘(ℝ, F) α '' s,
        ENNReal.ofReal
          (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) α ((extChartAt 𝓘(ℝ, F) α).symm w)) * 1
          ∂(Module.finBasis ℝ F).addHaar) =
      ∫⁻ w in (fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) '' s,
        ENNReal.ofReal (Real.sqrt (G w).det) ∂e.addHaar := by
    rw [addHaar_finBasis_eq_smul_basis e, Measure.restrict_smul, lintegral_smul_measure]
    have him_meas : MeasurableSet (extChartAt 𝓘(ℝ, F) α '' s) := by
      simpa only [him_chart] using hemb_U.measurableSet_image.mpr hs
    have hcongr :
        (∫⁻ w in extChartAt 𝓘(ℝ, F) α '' s,
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) α
            ((extChartAt 𝓘(ℝ, F) α).symm w)) * 1 ∂e.addHaar) =
        ∫⁻ w in (fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) '' s,
          ENNReal.ofReal |C.det| * ENNReal.ofReal (Real.sqrt (G w).det) ∂e.addHaar := by
      rw [← him_chart]
      refine setLIntegral_congr_fun him_meas fun w hw ↦ ?_
      rw [him_chart] at hw
      obtain ⟨z, _, rfl⟩ := hw
      have hw_mem : z.ofWithMetric.1 ∈ (U : Set F) := z.ofWithMetric.2
      rw [chartVolumeDensity_eq_abs_det_mul_sqrt e hg α _,
        extChartAt_withMetric_opens_symm_apply α hw_mem,
        ENNReal.ofReal_mul (abs_nonneg _), mul_one]
    have heFin_det :
        |((e.reindex (e.indexEquiv b)).toMatrix b).det| = |C.det| := rfl
    have hdet_inv : |C.det|⁻¹ * |C.det| = 1 := inv_mul_cancel₀ hC_ne
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.smul_def, smul_eq_mul,
      ← ENNReal.ofReal.eq_1, heFin_det, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      hdet_inv, ENNReal.ofReal_one, one_mul]
  rw [← setLIntegral_one (s := s), TauCeti.setLIntegral_riemannianVolume_of_subset hsub hs
    (fun _ ↦ 1), hdens_eq]
  have hembL : MeasurableEmbedding e.equivFunL := e.equivFunL.toHomeomorph.measurableEmbedding
  have him_e : (fun z : TauCeti.WithMetric g ↦ e.equivFun z.ofWithMetric.1) '' s =
      e.equivFunL '' ((fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) '' s) := by
    rw [Set.image_image]; rfl
  rw [← measure_map_equivFun_addHaar e, him_e, hembL.restrict_map,
    e.equivFunL.injective.preimage_image, hembL.lintegral_map]
  refine setLIntegral_congr_fun (hemb_U.measurableSet_image.mpr hs) fun x _ ↦ ?_
  rw [show e.equivFun.symm (e.equivFunL x) = x from e.equivFunL.symm_apply_apply x]

/-- Bochner integral on `TauCeti.WithMetric g` expressed in the basis coordinates `e.equivFun`. -/
theorem setIntegral_riemannianVolume_withMetric_eq_integral_equivFun {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    {G : F → Matrix κ κ ℝ}
    (hg : ∀ (y : U) (v w : TangentSpace 𝓘(ℝ, F) y),
      g.inner y v w = ∑ p : κ, ∑ q : κ, G y.1 p q * e.repr v p * e.repr w q)
    {s : Set (TauCeti.WithMetric g)} (hs : MeasurableSet s)
    (φ : TauCeti.WithMetric g → ℝ) :
    ∫ z in s, φ z ∂TauCeti.riemannianVolume 𝓘(ℝ, F) (TauCeti.WithMetric g) =
      ∫ y in ((fun z : TauCeti.WithMetric g ↦ e.equivFun z.ofWithMetric.1) '' s),
        Real.sqrt (G (e.equivFun.symm y)).det *
          Function.extend (Subtype.val : U → F)
            (fun w : U ↦ φ (TauCeti.WithMetric.toWithMetric g w)) (fun _ ↦ 0)
            (e.equivFun.symm y) ∂volume := by
  obtain rfl : ‹MeasurableSpace F› = TauCeti.extChartAtMeasurableSpaceE :=
    BorelSpace.measurable_eq
  let _ : MeasurableSpace F := TauCeti.extChartAtMeasurableSpaceE
  by_cases hne : Nonempty (TauCeti.WithMetric g)
  swap
  · have _ : IsEmpty (TauCeti.WithMetric g) := not_nonempty_iff.mp hne
    have hs_empty : s = ∅ := Set.eq_empty_of_isEmpty s
    subst hs_empty
    simp
  obtain ⟨α⟩ := hne
  have hsub : s ⊆ (chartAt F α).source := by
    rw [chartAt_withMetric_opens_source_eq_univ]; exact subset_univ s
  let b := Module.finBasis ℝ F
  let eFin := e.reindex (e.indexEquiv b)
  let C := eFin.toMatrix b
  have hC_ne : C.det ≠ 0 := by
    have hdet_eq : eFin.det b = C.det := Module.Basis.det_apply eFin b
    exact hdet_eq ▸ (eFin.isUnit_det b).ne_zero
  have him_chart : extChartAt 𝓘(ℝ, F) α '' s =
      (fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) '' s := by
    ext x
    constructor <;> rintro ⟨z, hz, rfl⟩
    · exact ⟨z, hz, (extChartAt_withMetric_opens_apply α z).symm⟩
    · exact ⟨z, hz, extChartAt_withMetric_opens_apply α z⟩
  have hemb_with :
      MeasurableEmbedding (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → U) := by
    rw [← TauCeti.WithMetric.coe_homeomorph g]
    exact (TauCeti.WithMetric.homeomorph g).measurableEmbedding
  have hemb_U : MeasurableEmbedding (fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) :=
    U.2.isOpenEmbedding_subtypeVal.measurableEmbedding.comp hemb_with
  have him_meas : MeasurableSet ((fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) '' s) :=
    hemb_U.measurableSet_image.mpr hs
  let φ_U : F → ℝ := Function.extend (Subtype.val : U → F)
    (fun w : U ↦ φ (TauCeti.WithMetric.toWithMetric g w)) (fun _ ↦ 0)
  rw [TauCeti.setIntegral_riemannianVolume_of_subset hsub hs φ, him_chart,
    addHaar_finBasis_eq_smul_basis e, Measure.restrict_smul, integral_smul_nnreal_measure]
  have hcongr :
      (∫ w in (fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) '' s,
        TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) α ((extChartAt 𝓘(ℝ, F) α).symm w) •
          φ ((extChartAt 𝓘(ℝ, F) α).symm w) ∂e.addHaar) =
      ∫ w in (fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) '' s,
        |C.det| • (Real.sqrt (G w).det * φ_U w) ∂e.addHaar := by
    refine setIntegral_congr_fun him_meas fun w hw ↦ ?_
    obtain ⟨z, _, rfl⟩ := hw
    have hsymm_eq : (extChartAt 𝓘(ℝ, F) α).symm z.ofWithMetric.1 = z := by
      have hmem : z ∈ (extChartAt 𝓘(ℝ, F) α).source := by
        rw [extChartAt_source, chartAt_withMetric_opens_source_eq_univ]; trivial
      conv_lhs => rw [← extChartAt_withMetric_opens_apply α z]
      exact (extChartAt 𝓘(ℝ, F) α).left_inv hmem
    have hφ_eq : φ_U z.ofWithMetric.1 = φ z := by
      rw [show φ_U z.ofWithMetric.1 =
        Function.extend (Subtype.val : U → F)
          (fun w : U ↦ φ (TauCeti.WithMetric.toWithMetric g w)) (fun _ ↦ 0)
          (Subtype.val z.ofWithMetric) from rfl,
        Subtype.val_injective.extend_apply, TauCeti.WithMetric.toWithMetric_ofWithMetric]
    rw [hsymm_eq, chartVolumeDensity_eq_abs_det_mul_sqrt e hg α z, hφ_eq, smul_eq_mul]
    ring
  rw [hcongr, integral_smul]
  have heFin_det :
      |((e.reindex (e.indexEquiv (Module.finBasis ℝ F))).toMatrix (Module.finBasis ℝ F)).det| =
        |C.det| := rfl
  have hcancel : (|C.det|⁻¹).toNNReal • (|C.det| •
      ∫ w in (fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) '' s,
        Real.sqrt (G w).det * φ_U w ∂e.addHaar) =
      ∫ w in (fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) '' s,
        Real.sqrt (G w).det * φ_U w ∂e.addHaar := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_smul,
      inv_mul_cancel₀ (abs_ne_zero.mpr hC_ne), one_smul]
  rw [heFin_det, hcancel]
  have hembL : MeasurableEmbedding e.equivFunL := e.equivFunL.toHomeomorph.measurableEmbedding
  have him_e : (fun z : TauCeti.WithMetric g ↦ e.equivFun z.ofWithMetric.1) '' s =
      e.equivFunL '' ((fun z : TauCeti.WithMetric g ↦ z.ofWithMetric.1) '' s) := by
    rw [Set.image_image]; rfl
  rw [← measure_map_equivFun_addHaar e, him_e, hembL.restrict_map,
    e.equivFunL.injective.preimage_image, hembL.integral_map]
  refine setIntegral_congr_fun him_meas fun x _ ↦ ?_
  rw [show e.equivFun.symm (e.equivFunL x) = x from e.equivFunL.symm_apply_apply x]

end ChartVolumeCoordinates

section FlowConjugationHelpers

private noncomputable def conjFlow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (Φ_M : Flow ℝ (TauCeti.WithMetric g)) (t : ℝ) (y : κ → ℝ) : κ → ℝ :=
  e.equivFunL (Function.extend (Subtype.val : U → F)
    (fun w : U ↦ (Φ_M t (TauCeti.WithMetric.toWithMetric g w)).ofWithMetric.1)
    (fun x ↦ x) (e.equivFunL.symm y))

private theorem conjFlow_of_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ F) {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (Φ_M : Flow ℝ (TauCeti.WithMetric g)) (t : ℝ) {x : F} (hx : x ∈ (U : Set F)) :
    conjFlow e Φ_M t (e.equivFunL x) =
      e.equivFunL (Φ_M t (TauCeti.WithMetric.toWithMetric g ⟨x, hx⟩)).ofWithMetric.1 := by
  rw [conjFlow, e.equivFunL.symm_apply_apply]
  exact congrArg e.equivFunL (Subtype.val_injective.extend_apply
    (fun w : U ↦ (Φ_M t (TauCeti.WithMetric.toWithMetric g w)).ofWithMetric.1)
    (fun u ↦ u) ⟨x, hx⟩)

private theorem conjFlow_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (Φ_M : Flow ℝ (TauCeti.WithMetric g)) (t : ℝ) (y : κ → ℝ)
    (hy : y ∈ e.equivFunL '' (U : Set F)) :
    conjFlow e Φ_M t y ∈ e.equivFunL '' (U : Set F) := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [conjFlow_of_mem e Φ_M t hx]
  exact ⟨_, (Φ_M t _).ofWithMetric.2, rfl⟩

private theorem conjFlow_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (Φ_M : Flow ℝ (TauCeti.WithMetric g)) (y : κ → ℝ) (hy : y ∈ e.equivFunL '' (U : Set F)) :
    conjFlow e Φ_M 0 y = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [conjFlow_of_mem e Φ_M 0 hx, Φ_M.map_zero_apply,
    TauCeti.WithMetric.ofWithMetric_toWithMetric]

private theorem conjFlow_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (Φ_M : Flow ℝ (TauCeti.WithMetric g)) (s t : ℝ) (y : κ → ℝ)
    (hy : y ∈ e.equivFunL '' (U : Set F)) :
    conjFlow e Φ_M (s + t) y = conjFlow e Φ_M s (conjFlow e Φ_M t y) := by
  obtain ⟨x, hx, rfl⟩ := hy
  let z₀ := TauCeti.WithMetric.toWithMetric g ⟨x, hx⟩
  let z₁ := Φ_M t z₀
  rw [conjFlow_of_mem e Φ_M (s + t) hx, conjFlow_of_mem e Φ_M t hx,
    conjFlow_of_mem e Φ_M s z₁.ofWithMetric.2, TauCeti.WithMetric.toWithMetric_ofWithMetric,
    Φ_M.map_add]

private theorem conjFlow_image {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (Φ_M : Flow ℝ (TauCeti.WithMetric g)) (t : ℝ) (s : Set (TauCeti.WithMetric g)) :
    (fun z : TauCeti.WithMetric g ↦ e.equivFun z.ofWithMetric.1) '' (Φ_M t '' s) =
      conjFlow e Φ_M t '' ((fun z : TauCeti.WithMetric g ↦ e.equivFun z.ofWithMetric.1) '' s) := by
  let π_c : TauCeti.WithMetric g → (κ → ℝ) := fun z ↦ e.equivFun z.ofWithMetric.1
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨π_c z, ⟨z, hz, rfl⟩, ?_⟩
    dsimp only
    rw [show e.equivFun (Φ_M t z).ofWithMetric.1 = e.equivFunL (Φ_M t z).ofWithMetric.1 from rfl,
      show π_c z = e.equivFunL z.ofWithMetric.1 from rfl,
      conjFlow_of_mem e Φ_M t z.ofWithMetric.2, TauCeti.WithMetric.toWithMetric_ofWithMetric]
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨Φ_M t z, ⟨z, hz, rfl⟩, ?_⟩
    dsimp only
    rw [show e.equivFun (Φ_M t z).ofWithMetric.1 = e.equivFunL (Φ_M t z).ofWithMetric.1 from rfl,
      show e.equivFun z.ofWithMetric.1 = e.equivFunL z.ofWithMetric.1 from rfl,
      conjFlow_of_mem e Φ_M t z.ofWithMetric.2, TauCeti.WithMetric.toWithMetric_ofWithMetric]

private theorem conjFlow_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (Φ_M : Flow ℝ (TauCeti.WithMetric g))
    (hΦ_M : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) 2 (Function.uncurry Φ_M)) :
    ContDiffOn ℝ 2 (Function.uncurry (conjFlow e Φ_M))
      (Set.univ ×ˢ (e.equivFunL '' (U : Set F))) := by
  classical
  let ψ : ℝ × U → F := fun p ↦ (Φ_M p.1 (TauCeti.WithMetric.toWithMetric g p.2)).ofWithMetric.1
  have hψ_md : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) 2 ψ := by
    have hbase : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) 2
        (fun p : ℝ × U ↦ Φ_M p.1 (TauCeti.WithMetric.toWithMetric g p.2)) :=
      hΦ_M.comp (contMDiff_fst.prodMk
        ((TauCeti.WithMetric.contMDiff_toWithMetric (g := g) (k := 2)).comp contMDiff_snd))
    exact contMDiff_subtype_val.comp
      ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := g) (k := 2)).comp hbase)
  have hψ_U : ContDiffOn ℝ 2 (fun p : ℝ × F ↦
      if hp : p.2 ∈ (U : Set F) then ψ (p.1, ⟨p.2, hp⟩) else 0) (Set.univ ×ˢ (U : Set F)) := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    have hca := (contMDiffAt_iff.mp (hψ_md ⟨t, ⟨x, hx⟩⟩)).2
    rw [(𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)).range_eq_univ, contDiffWithinAt_univ] at hca
    have hev : writtenInExtChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) (t, (⟨x, hx⟩ : U)) ψ =ᶠ[𝓝 (t, x)]
        fun p : ℝ × F ↦ if hp : p.2 ∈ (U : Set F) then ψ (p.1, ⟨p.2, hp⟩) else 0 := by
      have hU_mem : Set.univ ×ˢ (U : Set F) ∈ 𝓝 (t, x) :=
        (isOpen_univ.prod U.2).mem_nhds ⟨trivial, hx⟩
      filter_upwards [hU_mem] with p hp
      let q : ℝ × U := (p.1, ⟨p.2, hp.2⟩)
      have hq_mem : q ∈ (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (t, (⟨x, hx⟩ : U))).source := by
        rw [extChartAt_source, prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source,
          chartAt_self_eq, OpenPartialHomeomorph.refl_source, TopologicalSpace.Opens.chartAt_eq,
          chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr_source]
        exact ⟨trivial, trivial⟩
      have hsymm : (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (t, (⟨x, hx⟩ : U))).symm p = q := by
        conv_lhs =>
          rw [show p = (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (t, (⟨x, hx⟩ : U))) q from rfl]
        exact (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (t, (⟨x, hx⟩ : U))).left_inv hq_mem
      rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, hsymm,
        show (extChartAt 𝓘(ℝ, F) (ψ (t, ⟨x, hx⟩))) (ψ q) = ψ q from rfl]
      simp only [hp.2, ↓reduceDIte]
      rfl
    have hpt :
        (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (t, (⟨x, hx⟩ : U))) (t, ⟨x, hx⟩) = (t, x) := rfl
    rw [hpt] at hca
    exact (hca.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  have hcomp : ContDiffOn ℝ 2 (fun p : ℝ × (κ → ℝ) ↦
      e.equivFunL (if hp : e.equivFunL.symm p.2 ∈ (U : Set F)
        then ψ (p.1, ⟨e.equivFunL.symm p.2, hp⟩) else 0))
      (Set.univ ×ˢ (e.equivFunL '' (U : Set F))) := by
    have hlin : (ContDiff ℝ 2 (e.equivFunL : F → κ → ℝ)) := e.equivFunL.contDiff
    have hpre : ContDiffOn ℝ 2 (fun p : ℝ × (κ → ℝ) ↦ (p.1, e.equivFunL.symm p.2))
        (Set.univ ×ˢ (e.equivFunL '' (U : Set F))) :=
      (contDiff_fst.prodMk (e.equivFunL.symm.contDiff.comp contDiff_snd)).contDiffOn
    refine hlin.comp_contDiffOn (hψ_U.comp hpre ?_)
    rintro ⟨t, y⟩ ⟨_, hy⟩
    obtain ⟨x, hx, rfl⟩ := hy
    dsimp
    exact ⟨trivial, by rwa [e.equivFunL.symm_apply_apply]⟩
  refine hcomp.congr fun ⟨t, y⟩ ⟨_, hy⟩ ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hy
  have hy_mem : e.equivFunL.symm (e.equivFunL x) ∈ (U : Set F) := by
    rwa [e.equivFunL.symm_apply_apply]
  rw [Function.uncurry_apply_pair, conjFlow_of_mem e Φ_M t hx]
  simp only [hy_mem, ↓reduceDIte]
  have hpt : (⟨e.equivFunL.symm (e.equivFunL x), hy_mem⟩ : U) = ⟨x, hx⟩ :=
    Subtype.ext (e.equivFunL.symm_apply_apply x)
  rw [hpt]

private theorem conjFlow_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (Φ_M : Flow ℝ (TauCeti.WithMetric g)) (X_raw : F → F)
    (hΦ_ode : ∀ z, IsMIntegralCurve (fun t ↦ Φ_M t z) (liftWithMetricField g X_raw)) :
    ∀ t, ∀ y ∈ e.equivFunL '' (U : Set F),
      HasDerivAt (fun s ↦ conjFlow e Φ_M s y)
        (e.equivFun (X_raw (e.equivFun.symm (conjFlow e Φ_M t y)))) t := by
  intro t y hy
  obtain ⟨x, hx, rfl⟩ := hy
  let z₀ : TauCeti.WithMetric g := TauCeti.WithMetric.toWithMetric g ⟨x, hx⟩
  have hval : HasDerivAt (fun s ↦ (Φ_M s z₀).ofWithMetric.1)
      (X_raw (Φ_M t z₀).ofWithMetric.1) t := by
    let g₀ : TauCeti.WithMetric g → F := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric
    have hg₀ : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) g₀ (Φ_M t z₀) :=
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero).comp (Φ_M t z₀)
        (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric _).mdifferentiableAt
    refine (TauCeti.Manifold.hasDerivAt_comp_curve hg₀ (hΦ_ode z₀ t)).congr_deriv ?_
    change mvfderiv 𝓘(ℝ, F) (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) (Φ_M t z₀)
        (liftWithMetricField g X_raw (Φ_M t z₀)) =
      X_raw (Φ_M t z₀).ofWithMetric.1
    rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.Manifold.mvfderiv_subtype_val_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      liftWithMetricField_def, TauCeti.WithMetric.mfderiv_toWithMetric_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
  have hmap := e.equivFunL.hasFDerivAt.comp_hasDerivAt t hval
  have heq_fun : (fun s ↦ conjFlow e Φ_M s (e.equivFunL x)) =
      fun s ↦ e.equivFunL (Φ_M s z₀).ofWithMetric.1 := by
    funext s; exact conjFlow_of_mem e Φ_M s hx
  rw [heq_fun]
  refine hmap.congr_deriv ?_
  rw [conjFlow_of_mem e Φ_M t hx]
  change e.equivFunL (X_raw (Φ_M t z₀).ofWithMetric.1) =
    e.equivFun (X_raw (e.equivFun.symm (e.equivFunL (Φ_M t z₀).ofWithMetric.1)))
  rw [show e.equivFun.symm (e.equivFunL (Φ_M t z₀).ofWithMetric.1) = (Φ_M t z₀).ofWithMetric.1
    from e.equivFunL.symm_apply_apply _]
  rfl

private theorem coordDiv_conj_eq_coordDivBasis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F} {G : F → Matrix κ κ ℝ}
    (hG_cd : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ G y μ ν) U) (hG_pos : ∀ y ∈ U, 0 < (G y).det)
    {X_raw : F → F} (hX_cd : ContDiffOn ℝ 1 X_raw U) {x : F} (hx : x ∈ (U : Set F)) :
    coordDiv (fun y ↦ G (e.equivFun.symm y)) (fun y ↦ e.equivFun (X_raw (e.equivFun.symm y)))
        (e.equivFunL x) =
      coordDivBasis e G X_raw x := by
  let G_c : (κ → ℝ) → Matrix κ κ ℝ := fun y ↦ G (e.equivFun.symm y)
  let X_c : (κ → ℝ) → (κ → ℝ) := fun y ↦ e.equivFun (X_raw (e.equivFun.symm y))
  have hX_at : DifferentiableAt ℝ X_raw x :=
    (hX_cd.contDiffAt (U.2.mem_nhds hx)).differentiableAt one_ne_zero
  have hG_at : ∀ μ ν, DifferentiableAt ℝ (fun u ↦ G u μ ν) x := fun μ ν ↦
    ((hG_cd μ ν).contDiffAt (U.2.mem_nhds hx)).differentiableAt one_ne_zero
  have hdet_at : DifferentiableAt ℝ (fun u ↦ Real.sqrt (G u).det) x := by
    have hdet : DifferentiableAt ℝ (fun u ↦ (G u).det) x := by
      have heq : (fun u ↦ (G u).det) =
          fun u ↦ ∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : ℝ) * ∏ j, G u (σ j) j := by
        ext u; rw [Matrix.det_apply]; simp [Units.smul_def]
      rw [heq]
      refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
      exact (HasFDerivAt.finsetProd fun j _ ↦ (hG_at (σ j) j).hasFDerivAt).differentiableAt
    exact ((Real.hasDerivAt_sqrt (hG_pos x hx).ne').comp_hasFDerivAt x
      hdet.hasFDerivAt).differentiableAt
  rw [coordDiv_def, coordDivBasis_def]
  have hsq : Real.sqrt (G_c (e.equivFunL x)).det = Real.sqrt (G x).det := by simp [G_c]
  rw [hsq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomp : (fun y : κ → ℝ ↦ Real.sqrt (G_c y).det * X_c y k) =
      (fun u : F ↦ Real.sqrt (G u).det * e.repr (X_raw u) k) ∘ e.equivFunL.symm := by
    ext y; rfl
  have hprod_diff :
      DifferentiableAt ℝ (fun u : F ↦ Real.sqrt (G u).det * e.repr (X_raw u) k) x :=
    hdet_at.mul (((e.coord k).toContinuousLinearMap.hasFDerivAt.comp _
      hX_at.hasFDerivAt).differentiableAt)
  have hpd : HasFDerivAt (fun u : F ↦ Real.sqrt (G u).det * e.repr (X_raw u) k)
      (fderiv ℝ (fun u : F ↦ Real.sqrt (G u).det * e.repr (X_raw u) k) x)
      (e.equivFunL.symm (e.equivFunL x)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hprod_diff.hasFDerivAt
  have hfd := (hpd.comp (e.equivFunL x)
    (e.equivFunL.symm.hasFDerivAt (x := e.equivFunL x))).fderiv
  have hsing : e.equivFunL.symm (Pi.single k (1 : ℝ)) = e k := by
    apply e.equivFunL.injective
    rw [e.equivFunL.apply_symm_apply]
    ext j
    change (Pi.single k (1 : ℝ) : κ → ℝ) j = e.equivFun (e k) j
    by_cases hkj : k = j <;> simp [hkj]
  rw [hcomp, hfd]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    hsing]

end FlowConjugationHelpers

section ManifoldLiouvilleAndConservation

/-- **Riemannian Liouville theorem on `TauCeti.WithMetric g`** (`App-Geometry.tex:254-256`,
repaired with the metric density factor $\sqrt{\det G}$ inside the integral, i.e., integrating
`TauCeti.Manifold.divergence` against `TauCeti.riemannianVolume`):
along a $C^2$ flow of `liftWithMetricField g X_raw`, for every compactly contained measurable subset
$s \subseteq K$, $\frac{d}{dt}\big|_{t=t_0} \mathrm{vol}_g(\Phi_t(s)) =
\int_{\Phi_{t_0}(s)} \mathrm{div}_g(X)\,dV_g$. -/
theorem riemannianLiouville_withMetric {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    {G : F → Matrix κ κ ℝ}
    (hg : ∀ (y : U) (v w : TangentSpace 𝓘(ℝ, F) y),
      g.inner y v w = ∑ p : κ, ∑ q : κ, G y.1 p q * e.repr v p * e.repr w q)
    (hG_cd : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ G y μ ν) U) (hG_pos : ∀ y ∈ U, 0 < (G y).det)
    (Φ_M : Flow ℝ (TauCeti.WithMetric g))
    (hΦ_M : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) 2 (Function.uncurry Φ_M))
    {X_raw : F → F} (hX_cd : ContDiffOn ℝ 1 X_raw U)
    (hΦ_ode : ∀ z, IsMIntegralCurve (fun t ↦ Φ_M t z) (liftWithMetricField g X_raw))
    {K s : Set (TauCeti.WithMetric g)} (hK : IsCompact K) (hsK : s ⊆ K) (hs : MeasurableSet s)
    (t₀ : ℝ) :
    HasDerivAt (fun t ↦
        (TauCeti.riemannianVolume 𝓘(ℝ, F) (TauCeti.WithMetric g) (Φ_M t '' s)).toReal)
      (∫ z in Φ_M t₀ '' s, TauCeti.Manifold.divergence 𝓘(ℝ, F) (liftWithMetricField g X_raw) z
        ∂TauCeti.riemannianVolume 𝓘(ℝ, F) (TauCeti.WithMetric g)) t₀ := by
  let U₀ : Set (κ → ℝ) := e.equivFunL '' (U : Set F)
  have hU₀ : IsOpen U₀ := e.equivFunL.toHomeomorph.isOpenMap _ U.2
  let X_c : (κ → ℝ) → (κ → ℝ) := fun y ↦ e.equivFun (X_raw (e.equivFun.symm y))
  let G_c : (κ → ℝ) → Matrix κ κ ℝ := fun y ↦ G (e.equivFun.symm y)
  have hX_cd' : ContDiffOn ℝ 1 X_c U₀ := by
    refine e.equivFunL.contDiff.comp_contDiffOn (hX_cd.comp e.equivFunL.symm.contDiff.contDiffOn ?_)
    rintro y ⟨x, hx, rfl⟩; simpa using hx
  have hG_cd' : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ G_c y μ ν) U₀ := fun μ ν ↦ by
    refine (hG_cd μ ν).comp e.equivFunL.symm.contDiff.contDiffOn ?_
    rintro y ⟨x, hx, rfl⟩; simpa using hx
  have hG_pos' : ∀ y ∈ U₀, 0 < (G_c y).det := by
    rintro y ⟨x, hx, rfl⟩
    change 0 < (G (e.equivFunL.symm (e.equivFunL x))).det
    rw [e.equivFunL.symm_apply_apply]
    exact hG_pos x hx
  let π_c : TauCeti.WithMetric g → (κ → ℝ) := fun z ↦ e.equivFun z.ofWithMetric.1
  have hπ_cont : Continuous π_c :=
    e.equivFunL.continuous.comp
      (continuous_subtype_val.comp TauCeti.WithMetric.continuous_ofWithMetric)
  have hemb_with :
      MeasurableEmbedding (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → U) := by
    rw [← TauCeti.WithMetric.coe_homeomorph g]
    exact (TauCeti.WithMetric.homeomorph g).measurableEmbedding
  have hemb_π : MeasurableEmbedding π_c :=
    e.equivFunL.toHomeomorph.measurableEmbedding.comp
      (U.2.isOpenEmbedding_subtypeVal.measurableEmbedding.comp hemb_with)
  have hKU_c : π_c '' K ⊆ U₀ := by
    rintro _ ⟨z, _, rfl⟩; exact ⟨z.ofWithMetric.1, z.ofWithMetric.2, rfl⟩
  have hL := riemannianCoordLiouville hU₀ (conjFlow_contDiffOn e Φ_M hΦ_M) hX_cd'
    (conjFlow_mem e Φ_M) (conjFlow_zero e Φ_M) (conjFlow_add e Φ_M)
    (conjFlow_hasDerivAt e Φ_M X_raw hΦ_ode) hG_cd' hG_pos' (hK.image hπ_cont) hKU_c
    (Set.image_mono hsK) (hemb_π.measurableSet_image.mpr hs) t₀
  have hlhs_eq (t : ℝ) :
      (TauCeti.riemannianVolume 𝓘(ℝ, F) (TauCeti.WithMetric g) (Φ_M t '' s)).toReal =
        (∫⁻ y in conjFlow e Φ_M t '' (π_c '' s),
          ENNReal.ofReal (Real.sqrt (G_c y).det) ∂volume).toReal := by
    have hmeas_im : MeasurableSet (Φ_M t '' s) :=
      ((Φ_M.toHomeomorph t).measurableEmbedding).measurableSet_image.mpr hs
    rw [riemannianVolume_withMetric_eq_lintegral_equivFun e hg hmeas_im, conjFlow_image]
  have hrhs_eq :
      (∫ z in Φ_M t₀ '' s, TauCeti.Manifold.divergence 𝓘(ℝ, F) (liftWithMetricField g X_raw) z
        ∂TauCeti.riemannianVolume 𝓘(ℝ, F) (TauCeti.WithMetric g)) =
      ∫ y in conjFlow e Φ_M t₀ '' (π_c '' s),
        Real.sqrt (G_c y).det * coordDiv G_c X_c y ∂volume := by
    have hmeas_im : MeasurableSet (Φ_M t₀ '' s) :=
      ((Φ_M.toHomeomorph t₀).measurableEmbedding).measurableSet_image.mpr hs
    rw [setIntegral_riemannianVolume_withMetric_eq_integral_equivFun e hg hmeas_im, conjFlow_image]
    refine setIntegral_congr_fun
      (by rw [← conjFlow_image]; exact hemb_π.measurableSet_image.mpr hmeas_im) fun y hy ↦ ?_
    have hy' : y ∈ π_c '' (Φ_M t₀ '' s) := by rwa [conjFlow_image]
    obtain ⟨_, ⟨w, _, rfl⟩, rfl⟩ := hy'
    let z := Φ_M t₀ w
    have hsymm : e.equivFun.symm (π_c z) = (z.ofWithMetric : U).1 := e.equivFunL.symm_apply_apply _
    rw [hsymm, Subtype.val_injective.extend_apply, TauCeti.WithMetric.toWithMetric_ofWithMetric,
      tauCeti_divergence_eq_coordDivBasis e hg hG_cd hG_pos hX_cd z]
    change _ = Real.sqrt (G_c (π_c z)).det * coordDiv G_c X_c (e.equivFunL z.ofWithMetric.1)
    rw [coordDiv_conj_eq_coordDivBasis e hG_cd hG_pos hX_cd z.ofWithMetric.2]
    dsimp only [G_c]
    rw [hsymm]
  rw [hrhs_eq]
  exact hL.congr_of_eventuallyEq (Filter.Eventually.of_forall hlhs_eq)

/-- **Conservation of `TauCeti.riemannianVolume` for divergence-free flows**:
if $\mathrm{div}_G X = 0$ on $U$, then every time-$t$ map of the flow is `MeasurePreserving`
for `TauCeti.riemannianVolume`. -/
theorem measurePreserving_of_coordDivBasis_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ F)
    {U : TopologicalSpace.Opens F}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    {G : F → Matrix κ κ ℝ}
    (hg : ∀ (y : U) (v w : TangentSpace 𝓘(ℝ, F) y),
      g.inner y v w = ∑ p : κ, ∑ q : κ, G y.1 p q * e.repr v p * e.repr w q)
    (hG_cd : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ G y μ ν) U) (hG_pos : ∀ y ∈ U, 0 < (G y).det)
    (Φ_M : Flow ℝ (TauCeti.WithMetric g))
    (hΦ_M : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) 2 (Function.uncurry Φ_M))
    {X_raw : F → F} (hX_cd : ContDiffOn ℝ 1 X_raw U)
    (hΦ_ode : ∀ z, IsMIntegralCurve (fun t ↦ Φ_M t z) (liftWithMetricField g X_raw))
    (hdiv0 : ∀ y ∈ U, coordDivBasis e G X_raw y = 0) (t : ℝ) :
    MeasurePreserving (Φ_M t) (TauCeti.riemannianVolume 𝓘(ℝ, F) (TauCeti.WithMetric g))
      (TauCeti.riemannianVolume 𝓘(ℝ, F) (TauCeti.WithMetric g)) := by
  have hΦ_meas : Measurable (Φ_M t) := (Φ_M.toHomeomorph t).continuous.measurable
  refine ⟨hΦ_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hΦ_meas hs]
  let pre : Set (TauCeti.WithMetric g) := Φ_M t ⁻¹' s
  have hpre_meas : MeasurableSet pre := hΦ_meas hs
  have him_s : Φ_M t '' pre = s := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨Φ_M (-t) z, ?_, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩; exact hw
    · change Φ_M t (Φ_M (-t) z) ∈ s
      rw [← Φ_M.map_add, add_neg_cancel, Φ_M.map_zero_apply]; exact hz
    · rw [← Φ_M.map_add, add_neg_cancel, Φ_M.map_zero_apply]
  let U₀ : Set (κ → ℝ) := e.equivFunL '' (U : Set F)
  have hU₀ : IsOpen U₀ := e.equivFunL.toHomeomorph.isOpenMap _ U.2
  let X_c : (κ → ℝ) → (κ → ℝ) := fun y ↦ e.equivFun (X_raw (e.equivFun.symm y))
  let G_c : (κ → ℝ) → Matrix κ κ ℝ := fun y ↦ G (e.equivFun.symm y)
  have hX_cd' : ContDiffOn ℝ 1 X_c U₀ := by
    refine e.equivFunL.contDiff.comp_contDiffOn (hX_cd.comp e.equivFunL.symm.contDiff.contDiffOn ?_)
    rintro y ⟨x, hx, rfl⟩; simpa using hx
  have hG_cd' : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ G_c y μ ν) U₀ := fun μ ν ↦ by
    refine (hG_cd μ ν).comp e.equivFunL.symm.contDiff.contDiffOn ?_
    rintro y ⟨x, hx, rfl⟩; simpa using hx
  have hG_pos' : ∀ y ∈ U₀, 0 < (G_c y).det := by
    rintro y ⟨x, hx, rfl⟩
    change 0 < (G (e.equivFunL.symm (e.equivFunL x))).det
    rw [e.equivFunL.symm_apply_apply]
    exact hG_pos x hx
  have hdiv0' : ∀ y ∈ U₀, coordDiv G_c X_c y = 0 := by
    rintro y ⟨x, hx, rfl⟩
    change coordDiv (fun y ↦ G (e.equivFun.symm y)) (fun y ↦ e.equivFun (X_raw (e.equivFun.symm y)))
      (e.equivFunL x) = 0
    rw [coordDiv_conj_eq_coordDivBasis e hG_cd hG_pos hX_cd hx, hdiv0 x hx]
  let π_c : TauCeti.WithMetric g → (κ → ℝ) := fun z ↦ e.equivFun z.ofWithMetric.1
  let pre_c : Set (κ → ℝ) := π_c '' pre
  have hemb_with :
      MeasurableEmbedding (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → U) := by
    rw [← TauCeti.WithMetric.coe_homeomorph g]
    exact (TauCeti.WithMetric.homeomorph g).measurableEmbedding
  have hemb_π : MeasurableEmbedding π_c :=
    e.equivFunL.toHomeomorph.measurableEmbedding.comp
      (U.2.isOpenEmbedding_subtypeVal.measurableEmbedding.comp hemb_with)
  have hpre_c_U : pre_c ⊆ U₀ := by
    rintro _ ⟨z, _, rfl⟩; exact ⟨z.ofWithMetric.1, z.ofWithMetric.2, rfl⟩
  have hinv := coordDiv_zero_measure_invariant hU₀ (conjFlow_contDiffOn e Φ_M hΦ_M) hX_cd'
    (conjFlow_mem e Φ_M) (conjFlow_zero e Φ_M) (conjFlow_add e Φ_M)
    (conjFlow_hasDerivAt e Φ_M X_raw hΦ_ode) hG_cd' hG_pos' hdiv0' hpre_c_U
    (hemb_π.measurableSet_image.mpr hpre_meas) t
  have him_π : π_c '' s = conjFlow e Φ_M t '' pre_c := by
    rw [← him_s]; exact conjFlow_image e Φ_M t pre
  rw [riemannianVolume_withMetric_eq_lintegral_equivFun e hg hpre_meas,
    riemannianVolume_withMetric_eq_lintegral_equivFun e hg hs, him_π, hinv]

end ManifoldLiouvilleAndConservation

end Papers.arxiv_2405_07224
