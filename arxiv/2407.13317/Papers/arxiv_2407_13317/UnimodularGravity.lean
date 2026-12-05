module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Isidro, Claudio F. Paganini,
   Alessandro Pesci, "Gravitation as a Statistical Theory on the Light Cone", arXiv:2407.13317
   (v1), https://arxiv.org/abs/2407.13317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13317.ModifiedMeasureAction
public import Papers.arxiv_2407_13317.PLCBModifiedMeasure

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Disjointed
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

/-!
# Unimodular Gravity from a Density of States and Non-Uniqueness

Formalization of Section 6.1 (`\subsection{Unimodular Gravity from a Density of States}`,
`main.tex` lines 510–527) of Isidro, Paganini, and Pesci, *Gravitation as a Statistical Theory on
the Light Cone* (`arXiv:2407.13317v1`) under standard Lean axioms.

## Main declarations

* Guendelman covariant two-measure Unimodular Gravity (`main.tex` L511–514):
  `ugTwoMeasureAction`, `ugTwoMeasure_deltaA_const`, `ugTwoMeasure_deltaLambda_measure`,
  `exists_ugTwoMeasure_stationary_minkowski`, `ugTwoMeasureAction_shift_invariant`,
  `ugTwoMeasure_setIntegral_shift_invariant`, `ugTwoMeasureAction_shift_compensation`,
  `ugTwoMeasure_deltaA_shift_invariant`.
* PLCB constrained Unimodular Gravity (`main.tex` Eqs. `(6.15)`–`(6.16)`,
  `\eqref{eq:unimodular}`–`\eqref{eq:constraint}`):
  `ugPLCBAction`, `ugPLCBConstraint`, `ugPLCBAction_eq`, `ugPLCBConstraint_eq`,
  `ugPLCB_deltaP_const_lambda`, `ugPLCB_deltaLambda_const_chi`,
  `ugPLCBTwoMeasureAction`, `ugPLCBTwoMeasure_deltaP_const_lambda`,
  `ugPLCBTwoMeasure_deltaLambda_ratio_one`.
* Literal `(6.15)`–`(6.16)` unconstrained-`δΛ` counterexample (see `README.md`,
  `## Formalization Notes`, Item 3): `exists_ugLiteral_stationarity_without_const_chi`.
* State non-uniqueness (`main.tex` L526):
  `annularStateDensity`, `annularStateDensity_nonneg`, `annularStateDensity_measurable`,
  `gravitationalStateDensity_annularStateDensity`, `lightConeExpectation_annularStateDensity`,
  `exists_plcbMeasures_same_density_and_expectation`.

## Source correspondence

* `main.tex` (`arXiv:2407.13317v1`, Section 6.1, lines 510–527):
  - Covariant two-measure UG action (`main.tex` L512–514): `ugTwoMeasureAction`,
    `ugTwoMeasure_deltaA_const`, `ugTwoMeasure_deltaLambda_measure`,
    `exists_ugTwoMeasure_stationary_minkowski`.
  - Volume-preserving and covariant shift invariance (`main.tex` L511–512):
    `ugTwoMeasureAction_shift_invariant`, `ugTwoMeasure_setIntegral_shift_invariant`,
    `ugTwoMeasureAction_shift_compensation`, `ugTwoMeasure_deltaA_shift_invariant`.
  - Constrained PLCB UG action & constraint (`\eqref{eq:unimodular}`–`\eqref{eq:constraint}`):
    `ugPLCBAction`, `ugPLCBConstraint`, `ugPLCB_deltaP_const_lambda`,
    `ugPLCB_deltaLambda_const_chi`, plus two-measure variant `ugPLCBTwoMeasureAction`.
  - State non-uniqueness (`main.tex` L526): `annularStateDensity`,
    `exists_plcbMeasures_same_density_and_expectation`.

## Formalization notes

* As documented in `Papers/arxiv_2407_13317/README.md` (`## Formalization Notes`, Item 3), in
  Section 6.1 (`main.tex` Eqs. `(6.15)`–`(6.16)`, lines 516–525), treating `Λ` as an arbitrary
  dynamical field while varying `S = ∫ √-g ⟨R + 2 Λ + L_m⟩` and `∫ √-g ⟨Λ⟩ = const` independently
  via unconstrained `δΛ` does not force `χ = const` because the unconstrained `δΛ` variation
  `∫_M 2 δΛ χ dV_g = 0` subject to `δ(∫_M Λ χ dV_g) = ∫_M δΛ χ dV_g = 0` is identically satisfied
  for *every* `χ`. Formulating the PLCB two-measure action `∫_M (R + 2 Λ + L_m) dV_g -
  2 ∫_M Λ χ dV_g` yields `χ = 1`, while volume-preserving variations `∫ δΛ dV_g = 0` yield
  `χ = const` (`ugPLCB_deltaLambda_const_chi`). The literal unconstrained-`δΛ` discrepancy is
  witnessed explicitly in 4D Minkowski space by `exists_ugLiteral_stationarity_without_const_chi`.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_13317

open Bundle Filter LorentzianGeometry MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Covariant Two-Measure Unimodular Gravity (`main.tex` L511–514) -/

section TwoMeasureUnimodular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Covariant two-measure Unimodular Gravity action (`main.tex` L512)**:
`S = ∫_M (R + 2 Λ + L_m) dV_g - ∫_M (2 Λ) dA` on an oriented boundaryless 4-manifold. -/
def ugTwoMeasureAction [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (R_scal Lambda Lm : M → ℝ) (A : RoughForm I M ℝ 3) : ℝ :=
  (∫ x, (R_scal x + 2 * Lambda x + Lm x) ∂g.volume) -
    TauCeti.integralTopForm o (fun x ↦ (2 * Lambda x) • TauCeti.mextDeriv A x)

theorem ugTwoMeasureAction_def [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (R_scal Lambda Lm : M → ℝ) (A : RoughForm I M ℝ 3) :
    ugTwoMeasureAction g o R_scal Lambda Lm A =
      (∫ x, (R_scal x + 2 * Lambda x + Lm x) ∂g.volume) -
        TauCeti.integralTopForm o (fun x ↦ (2 * Lambda x) • TauCeti.mextDeriv A x) := by rfl

/-- **Gauge-potential variation (`δA`, `main.tex` L514)**: if `ugTwoMeasureAction` is stationary
under all compactly supported smooth 3-form variations `A ↦ A + δA`, then the dynamical scalar
`Λ` is constant on any connected boundaryless smooth 4-manifold. -/
theorem ugTwoMeasure_deltaA_const [BoundarylessManifold I M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    {Lambda : M → ℝ} (hLambda : ContMDiff I 𝓘(ℝ, ℝ) 1 Lambda)
    (hstat : ∀ δA : RoughForm I M ℝ 3, IsSmoothForm I ∞ δA →
      IsCompact (_root_.tsupport (α := E [⋀^Fin 3]→L[ℝ] ℝ) δA) →
      TauCeti.integralTopForm o (fun x ↦ (2 * Lambda x) • TauCeti.mextDeriv δA x) = 0)
    (x y : M) : Lambda x = Lambda y := by
  have h2Lambda : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun z ↦ 2 * Lambda z) :=
    contMDiff_const.mul hLambda
  have heq := eq_const_of_forall_integralTopForm_smul_mextDeriv_eq_zero o h2Lambda hstat x y
  linarith

private theorem addHaar_finBasisOfFinrankEq_ug {k : ℕ} [MeasurableSpace E] [BorelSpace E]
    (hk : Module.finrank ℝ E = k) :
    (Module.finBasisOfFinrankEq ℝ E hk).addHaar = (Module.finBasis ℝ E).addHaar := by
  rw [Module.finBasisOfFinrankEq, Module.Basis.addHaar_eq_iff,
    Module.Basis.parallelepiped_reindex]
  exact (Module.finBasis ℝ E).addHaar_self

private theorem integralTopForm_smul_eq_integral_modifiedMeasureRatio_of_hasCompactSupport
    [IsManifold I ∞ M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {η : RoughForm I M ℝ 4}
    (hη : IsSmoothForm I 0 η) {f : M → ℝ} (hf : Continuous f) (hcf : HasCompactSupport f) :
    TauCeti.integralTopForm o (fun x ↦ f x • η x) =
      ∫ x, f x * modifiedMeasureRatio g o η x ∂g.volume := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨l, rfl⟩ := o.exists_lift
  set o' := TauCeti.Manifold.Orientation.mk l
  have hk4 : Module.finrank ℝ E = 4 := by simpa using o'.card_eq.symm
  let b : Module.Basis (Fin 4) ℝ E := Module.finBasisOfFinrankEq ℝ E hk4
  let φ : RoughForm I M ℝ 4 := fun x ↦ f x • η x
  have hφ_smooth : IsSmoothForm I 0 φ := hη.fun_smul (contMDiff_zero_iff.2 hf)
  have hφ_supp : _root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) φ ⊆ tsupport f :=
    _root_.tsupport_smul_subset_left f (show M → E [⋀^Fin 4]→L[ℝ] ℝ from η)
  have hcφ : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) φ) :=
    hcf.of_isClosed_subset (isClosed_tsupport _) hφ_supp
  have hiφ : IntegrableTopForm φ := hφ_smooth.integrableTopForm hcφ b
  obtain ⟨m, α, u, _, hu, hcover⟩ := exists_finite_precompact_chart_cover (I := I) hcf
  have hcover_φ : _root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) φ ⊆ ⋃ i, u i :=
    hφ_supp.trans hcover
  rw [TauCeti.integralTopForm_eq_sum_disjointed_chart_integrals l φ hiφ b α u
    (fun i ↦ (hu i).1) (fun i ↦ (hu i).2.1) hcover_φ, Finset.mul_sum]
  let s : Fin m → Set M := disjointed u
  have hs_meas : ∀ i, MeasurableSet (s i) := fun i ↦ by
    rw [show s i = u i \ (Finset.Iio i).sup u from disjointed_apply u i,
      Finset.sup_set_eq_biUnion]
    exact (hu i).1.measurableSet.diff
      ((Finset.Iio i).measurableSet_biUnion fun j _ ↦ (hu j).1.measurableSet)
  have hs_disj : Pairwise (Function.onFun Disjoint s) := disjoint_disjointed u
  have hs_union : (⋃ i, s i) = ⋃ i, u i := iUnion_disjointed
  let F_int : M → ℝ := fun x ↦ f x * modifiedMeasureRatio g o' η x
  have hF_cont : Continuous F_int := hf.mul (continuous_modifiedMeasureRatio g o' hη)
  have hF_supp : tsupport F_int ⊆ tsupport f := tsupport_mul_subset_left
  have hF_compact : HasCompactSupport F_int :=
    hcf.of_isClosed_subset (isClosed_tsupport _) hF_supp
  have hF_int : Integrable F_int g.volume := hF_cont.integrable_of_hasCompactSupport hF_compact
  have hcompl_zero : ∀ x ∉ ⋃ i, s i, F_int x = 0 := by
    intro x hx
    rw [hs_union] at hx
    exact image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hcover (hF_supp hts))
  have hrhs : ∫ x, F_int x ∂g.volume = ∑ i : Fin m, ∫ x in s i, F_int x ∂g.volume := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero]
    exact integral_iUnion_fintype hs_meas hs_disj fun i ↦ hF_int.integrableOn
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsi_sub_ext : s i ⊆ (extChartAt I (α i)).source :=
    (disjointed_subset u i).trans (hu i).2.1
  have hsi_sub_chart : s i ⊆ (chartAt H (α i)).source := by
    rwa [← extChartAt_source (I := I)]
  have hb_haar : b.addHaar = (Module.finBasis ℝ E).addHaar := addHaar_finBasisOfFinrankEq_ug hk4
  rw [← integral_const_mul, hb_haar, g.setIntegral_volume_of_subset hsi_sub_chart (hs_meas i) F_int]
  change ∫ y in extChartAt I (α i) '' s i, _ ∂(Module.finBasis ℝ E).addHaar = _
  have himg_meas : MeasurableSet (extChartAt I (α i) '' s i) :=
    (hs_meas i).image_extChartAt (α i) hsi_sub_ext
  refine setIntegral_congr_fun himg_meas ?_
  rintro y ⟨x, hxs, rfl⟩
  dsimp only
  have hx_ext : x ∈ (extChartAt I (α i)).source := hsi_sub_ext hxs
  have hsymm : (extChartAt I (α i)).symm (extChartAt I (α i) x) = x :=
    (extChartAt I (α i)).left_inv hx_ext
  have hφ_chart : φ.signedInChartAt b (α i) (fun z ↦ l.signAt (α i) z) (extChartAt I (α i) x) =
      f x * η.signedInChartAt b (α i) (fun z ↦ l.signAt (α i) z) (extChartAt I (α i) x) := by
    rw [φ.signedInChartAt_apply_of_mem_source b (α i) (fun z ↦ l.signAt (α i) z) hx_ext,
      η.signedInChartAt_apply_of_mem_source b (α i) (fun z ↦ l.signAt (α i) z) hx_ext,
      RoughForm.inChartAt_fun_smul, hsymm]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  rw [hφ_chart, hsymm]
  have hrel := signedInChartAt_eq_chartVolumeDensity_mul_modifiedMeasureRatio g l η (α i) hx_ext
  dsimp only [F_int, smul_eq_mul]
  linear_combination f x * hrel

private theorem eq_one_of_forall_integral_mul_eq_zero [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {χ : M → ℝ} (hχ_cont : Continuous χ)
    (hstat : ∀ δLambda : M → ℝ, Continuous δLambda → HasCompactSupport δLambda →
      (∫ y, 2 * δLambda y ∂g.volume) - ∫ y, (2 * δLambda y) * χ y ∂g.volume = 0)
    (x : M) : χ x = 1 := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  by_contra hne
  have hdiff_ne : 1 - χ x ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  let sgn : ℝ := if 0 < 1 - χ x then 1 else -1
  have hsgn_pos : 0 < sgn * (1 - χ x) := by
    dsimp only [sgn]; split_ifs with hp
    · simpa using hp
    · have : 1 - χ x < 0 := lt_of_le_of_ne (not_lt.1 hp) hdiff_ne; linarith
  have hcont_sgn : Continuous (fun y ↦ sgn * (1 - χ y)) :=
    continuous_const.mul (continuous_const.sub hχ_cont)
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    ((isOpen_Ioi.preimage hcont_sgn).mem_nhds hsgn_pos)
  let δLambda : M → ℝ := fun y ↦ sgn * b y
  have hδ_cont : Continuous δLambda := continuous_const.mul b.continuous
  have hδ_supp : HasCompactSupport δLambda := b.hasCompactSupport.mul_left
  have h1_int : Integrable (fun y ↦ 2 * δLambda y) g.volume :=
    (continuous_const.mul hδ_cont).integrable_of_hasCompactSupport hδ_supp.mul_left
  have hχδ_int : Integrable (fun y ↦ (2 * δLambda y) * χ y) g.volume :=
    ((continuous_const.mul hδ_cont).mul hχ_cont).integrable_of_hasCompactSupport
      hδ_supp.mul_left.mul_right
  have hs := hstat δLambda hδ_cont hδ_supp
  rw [← integral_sub h1_int hχδ_int,
    show (fun y ↦ 2 * δLambda y - 2 * δLambda y * χ y) =
      fun y ↦ 2 * (b y * (sgn * (1 - χ y))) by ext y; dsimp only [δLambda]; ring] at hs
  have hpos_int : 0 < ∫ y, 2 * (b y * (sgn * (1 - χ y))) ∂g.volume := by
    have hnn : ∀ y, 0 ≤ 2 * (b y * (sgn * (1 - χ y))) := fun y ↦ by
      by_cases hy : y ∈ tsupport (b : M → ℝ)
      · exact mul_nonneg (by norm_num) (mul_nonneg b.nonneg (hb hy).le)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have hcont_f : Continuous (fun y ↦ 2 * (b y * (sgn * (1 - χ y)))) :=
      continuous_const.mul (b.continuous.mul hcont_sgn)
    have hint_f : Integrable (fun y ↦ 2 * (b y * (sgn * (1 - χ y)))) g.volume :=
      hcont_f.integrable_of_hasCompactSupport b.hasCompactSupport.mul_right.mul_left
    rw [integral_pos_iff_support_of_nonneg hnn hint_f]
    have hx0 : 0 < 2 * (b x * (sgn * (1 - χ x))) := by
      rw [b.eq_one, one_mul]; exact mul_pos (by norm_num) hsgn_pos
    exact ((isOpen_Ioi.preimage hcont_f).measure_pos g.volume ⟨x, hx0⟩).trans_le
      (measure_mono fun y hy ↦ ne_of_gt hy)
  linarith

/-- **Auxiliary-scalar variation (`δΛ`, `main.tex` L514)**: if `ugTwoMeasureAction` is stationary
under compactly supported continuous variations `Λ ↦ Λ + δΛ`, then
`modifiedMeasureRatio g o (dA) = 1` (`Φ(A) = √|g|`) everywhere on `M`. -/
theorem ugTwoMeasure_deltaLambda_measure [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    {A : RoughForm I M ℝ 3} (hA : IsSmoothForm I 1 A)
    (hstat : ∀ δLambda : M → ℝ, Continuous δLambda → HasCompactSupport δLambda →
      (∫ x, 2 * δLambda x ∂g.volume) -
        TauCeti.integralTopForm o (fun x ↦ (2 * δLambda x) • TauCeti.mextDeriv A x) = 0)
    (x : M) : modifiedMeasureRatio g o (TauCeti.mextDeriv A) x = 1 := by
  refine eq_one_of_forall_integral_mul_eq_zero g
    (continuous_modifiedMeasureRatio g o hA.continuous_mextDeriv)
    (fun δLambda hcont hsupp ↦ ?_) x
  have hs := hstat δLambda hcont hsupp
  have hbr := integralTopForm_smul_eq_integral_modifiedMeasureRatio_of_hasCompactSupport g o
    hA.continuous_mextDeriv (f := fun y ↦ 2 * δLambda y) (continuous_const.mul hcont)
    hsupp.mul_left
  rw [hbr] at hs
  exact hs

private def basisComplement3FormUg (b : Module.Basis (Fin 4) ℝ E) (i : Fin 4) :
    E [⋀^Fin 3]→L[ℝ] ℝ :=
  let L : Fin 3 → E →L[ℝ] ℝ := fun m ↦ (b.coord (i.succAbove m)).toContinuousLinearMap
  let η₁ : E [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (L 2)
  let η₂ : E [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.alternatizeUncurryFin ((L 1).smulRight η₁)
  ContinuousAlternatingMap.alternatizeUncurryFin ((L 0).smulRight η₂)

private lemma basisComplement3FormUg_removeNth (b : Module.Basis (Fin 4) ℝ E) (i j : Fin 4) :
    basisComplement3FormUg b i (j.removeNth b) = if j = i then 1 else 0 := by
  dsimp only [basisComplement3FormUg]
  fin_cases i <;> fin_cases j <;>
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.removeNth, Fin.succAbove, Fin.tail, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]

private theorem chartVolumeDensity_minkowskiMetric3_const (α y : MinkowskiSpace 3) :
    (minkowskiMetric 3).chartVolumeDensity α y = (minkowskiMetric 3).chartVolumeDensity 0 0 := by
  have hframe (β z : MinkowskiSpace 3) (k : Fin (Module.finrank ℝ (MinkowskiSpace 3))) :
      (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, MinkowskiSpace 3)) β k z : MinkowskiSpace 3) =
        Module.finBasis ℝ (MinkowskiSpace 3) k := by
    rw [Riemannian.Tensor.chartLocalFrame_def,
      ← symmL_basis_eq_localFrame (Module.finBasis ℝ (MinkowskiSpace 3)) (by simp),
      TangentBundle.symmL_model_space]
    rfl
  have hgram : (minkowskiMetric 3).chartGramMatrix α y =
      (minkowskiMetric 3).chartGramMatrix 0 0 := by
    ext i j
    rw [ContMDiffNondegenerateMetric.chartGramMatrix_apply,
      ContMDiffNondegenerateMetric.chartGramMatrix_apply,
      minkowskiMetric_apply, minkowskiMetric_apply]
    change inner ℝ ((Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, MinkowskiSpace 3)) α i y :
          MinkowskiSpace 3).2)
        ((Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, MinkowskiSpace 3)) α j y :
          MinkowskiSpace 3).2) -
      (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, MinkowskiSpace 3)) α i y :
          MinkowskiSpace 3).1 *
        (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, MinkowskiSpace 3)) α j y :
          MinkowskiSpace 3).1 =
      inner ℝ ((Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, MinkowskiSpace 3)) 0 i 0 :
          MinkowskiSpace 3).2)
        ((Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, MinkowskiSpace 3)) 0 j 0 :
          MinkowskiSpace 3).2) -
      (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, MinkowskiSpace 3)) 0 i 0 :
          MinkowskiSpace 3).1 *
        (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, MinkowskiSpace 3)) 0 j 0 :
          MinkowskiSpace 3).1
    simp only [hframe]
  simp only [ContMDiffNondegenerateMetric.chartVolumeDensity_def, hgram]

/-- **Simultaneous non-vacuity witness on 4D Minkowski spacetime**: for any constant cosmological
parameter `Λ₀ : ℝ`, there exist an orientation `o`, a smooth 3-form potential `A`
(`IsSmoothForm I₀ ∞ A`), and the constant scalar field `Lambda ≡ Λ₀` on `MinkowskiSpace 3`
simultaneously satisfying the `δA`-stationarity hypothesis of `ugTwoMeasure_deltaA_const`, the
`δΛ`-stationarity hypothesis of `ugTwoMeasure_deltaLambda_measure`, and
`modifiedMeasureRatio g o (mextDeriv A) x = 1` everywhere. -/
theorem exists_ugTwoMeasure_stationary_minkowski (Λ₀ : ℝ) :
    let F := MinkowskiSpace 3
    let I₀ := 𝓘(ℝ, F)
    let g := minkowskiMetric 3
    ∃ (o : TauCeti.Manifold.Orientation I₀ F (Fin 4))
      (A : RoughForm I₀ F ℝ 3) (Lambda : F → ℝ),
      (∀ x : F, Lambda x = Λ₀) ∧
      IsSmoothForm I₀ ∞ A ∧
      IsSmoothForm I₀ 1 A ∧
      ContMDiff I₀ 𝓘(ℝ, ℝ) 1 Lambda ∧
      (∀ δA : RoughForm I₀ F ℝ 3, IsSmoothForm I₀ ∞ δA →
        IsCompact (_root_.tsupport (α := F [⋀^Fin 3]→L[ℝ] ℝ) δA) →
        TauCeti.integralTopForm o (fun x ↦ (2 * Lambda x) • TauCeti.mextDeriv δA x) = 0) ∧
      (∀ δLambda : F → ℝ, Continuous δLambda → HasCompactSupport δLambda →
        (∫ x, 2 * δLambda x ∂g.volume) -
          TauCeti.integralTopForm o (fun x ↦ (2 * δLambda x) • TauCeti.mextDeriv A x) = 0) ∧
      (∀ x : F, modifiedMeasureRatio g o (TauCeti.mextDeriv A) x = 1) := by
  let F := MinkowskiSpace 3
  let I₀ := 𝓘(ℝ, F)
  let g := minkowskiMetric 3
  have hfin : Module.finrank ℝ F = 4 := by
    change Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ F := by rw [Fintype.card_fin, hfin]
  let b : Module.Basis (Fin 4) ℝ F := Module.finBasisOfFinrankEq ℝ F hfin
  let o : TauCeti.Manifold.Orientation I₀ F (Fin 4) :=
    TauCeti.Manifold.Orientation.model b.orientation hcard
  let c : ℝ := g.chartVolumeDensity 0 0
  let L0 : F →L[ℝ] ℝ := (b.coord 0).toContinuousLinearMap
  let ω₃ : F [⋀^Fin 3]→L[ℝ] ℝ := basisComplement3FormUg b 0
  let A : RoughForm I₀ F ℝ 3 := fun x ↦ (c * L0 x) • ω₃
  let Lambda : F → ℝ := fun _ ↦ Λ₀
  have hA_cd : ContDiff ℝ ∞ (fun x : F ↦ (c * L0 x) • ω₃) :=
    (contDiff_const.mul L0.contDiff).smul (contDiff_const (c := ω₃))
  have hA_inf : IsSmoothForm I₀ ∞ A := TauCeti.isSmoothForm_modelSpace_iff.2 hA_cd
  have hA_1 : IsSmoothForm I₀ 1 A := hA_inf.of_le (by simp)
  have hLambda_1 : ContMDiff I₀ 𝓘(ℝ, ℝ) 1 Lambda := contMDiff_const
  have hdA_apply : ∀ x : F, TauCeti.mextDeriv A x b = c := fun x ↦ by
    have hfx : DifferentiableAt ℝ (fun y : F ↦ c * L0 y) x :=
      L0.differentiableAt.const_mul c
    have hfderiv : fderiv ℝ (fun y : F ↦ c * L0 y) x = c • L0 :=
      (L0.hasFDerivAt.const_mul c).fderiv
    rw [TauCeti.mextDeriv_eq_extDeriv]
    change extDeriv ((fun y : F ↦ c * L0 y) • fun _ : F ↦ ω₃) x b = c
    rw [TauCeti.extDeriv_function_smul hfx (differentiableAt_const ω₃),
      ContinuousAlternatingMap.extDeriv_const, Pi.zero_apply, smul_zero, zero_add, hfderiv,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ContinuousAlternatingMap.smul_apply, ω₃, basisComplement3FormUg_removeNth, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_zero, pow_zero, one_mul]
    change c * b.coord 0 (b 0) = c
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  have hratio : ∀ x : F, modifiedMeasureRatio g o (TauCeti.mextDeriv A) x = 1 := fun x ↦ by
    rw [modifiedMeasureRatio_def]
    have hb_eq : (Module.finBasisOfFinrankEq ℝ F (by simpa using o.card_eq.symm) :
        Module.Basis (Fin 4) ℝ F) = b := rfl
    rw [hb_eq, hdA_apply x]
    have hsign : _root_.Orientation.signBasis (o.orientationAt x) b = 1 := by
      change _root_.Orientation.signBasis
        ((TauCeti.Manifold.Orientation.model (I := I₀) b.orientation hcard).orientationAt x) b = 1
      rw [TauCeti.Manifold.Orientation.orientationAt_model]
      exact _root_.Orientation.signBasis_orientation b
    rw [hsign, Units.val_one, Int.cast_one, one_mul, chartVolumeDensity_minkowskiMetric3_const x x]
    exact div_self (g.chartVolumeDensity_pos 0 (by simp)).ne'
  have hδA_stat : ∀ δA : RoughForm I₀ F ℝ 3, IsSmoothForm I₀ ∞ δA →
      IsCompact (_root_.tsupport (α := F [⋀^Fin 3]→L[ℝ] ℝ) δA) →
      TauCeti.integralTopForm o (fun x ↦ (2 * Lambda x) • TauCeti.mextDeriv δA x) = 0 := by
    intro δA hδA hcδA
    have hEq : (fun x : F ↦ (2 * Lambda x) • TauCeti.mextDeriv δA x : RoughForm I₀ F ℝ 4) =
        (2 * Λ₀ : ℝ) • TauCeti.mextDeriv δA := by
      ext x v; simp [Lambda]
    rw [hEq, TauCeti.integralTopForm_smul,
      TauCeti.integralTopForm_mextDeriv_eq_zero o (hδA.of_le (by simp)) hcδA, mul_zero]
  have hδΛ_stat : ∀ δLambda : F → ℝ, Continuous δLambda → HasCompactSupport δLambda →
      (∫ x, 2 * δLambda x ∂g.volume) -
        TauCeti.integralTopForm o (fun x ↦ (2 * δLambda x) • TauCeti.mextDeriv A x) = 0 := by
    intro δLambda hcont hsupp
    rw [integralTopForm_smul_eq_integral_modifiedMeasureRatio_of_hasCompactSupport g o
      hA_1.continuous_mextDeriv (f := fun y ↦ 2 * δLambda y) (continuous_const.mul hcont)
      hsupp.mul_left]
    simp only [hratio, mul_one, sub_self]
  exact ⟨o, A, Lambda, fun _ ↦ rfl, hA_inf, hA_1, hLambda_1, hδA_stat, hδΛ_stat, hratio⟩

/-- **Volume-preserving shift invariance of `ugTwoMeasureAction` (`main.tex` L511–512)**:
whenever two metrics `g₁, g₂` share the same finite volume measure `g₁.volume = g₂.volume`,
adding any constant `C` to the matter Lagrangian `L_m` leaves the action difference
`ugTwoMeasureAction g₂ ... - ugTwoMeasureAction g₁ ...` unchanged. -/
theorem ugTwoMeasureAction_shift_invariant [IsManifold I ∞ M] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M]
    (g₁ g₂ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hvol : g₁.volume = g₂.volume) [IsFiniteMeasure g₁.volume]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (C : ℝ)
    {R₁ R₂ Lambda Lm₁ Lm₂ : M → ℝ}
    (h1 : Integrable (fun x ↦ R₁ x + 2 * Lambda x + Lm₁ x) g₁.volume)
    (h2 : Integrable (fun x ↦ R₂ x + 2 * Lambda x + Lm₂ x) g₂.volume)
    (A : RoughForm I M ℝ 3) :
    ugTwoMeasureAction g₂ o R₂ Lambda (fun x ↦ Lm₂ x + C) A -
        ugTwoMeasureAction g₁ o R₁ Lambda (fun x ↦ Lm₁ x + C) A =
      ugTwoMeasureAction g₂ o R₂ Lambda Lm₂ A -
        ugTwoMeasureAction g₁ o R₁ Lambda Lm₁ A := by
  have _ : IsFiniteMeasure g₂.volume := hvol ▸ ‹IsFiniteMeasure g₁.volume›
  have h1_eq : (fun x ↦ R₁ x + 2 * Lambda x + (Lm₁ x + C)) =
      fun x ↦ (R₁ x + 2 * Lambda x + Lm₁ x) + C := by ext x; ring
  have h2_eq : (fun x ↦ R₂ x + 2 * Lambda x + (Lm₂ x + C)) =
      fun x ↦ (R₂ x + 2 * Lambda x + Lm₂ x) + C := by ext x; ring
  rw [ugTwoMeasureAction_def, ugTwoMeasureAction_def, ugTwoMeasureAction_def,
    ugTwoMeasureAction_def, h1_eq, h2_eq,
    integral_add h1 (integrable_const C), integral_add h2 (integrable_const C),
    integral_const, integral_const, hvol]
  ring

/-- **Localized volume-preserving shift invariance (`main.tex` L511)**: on any finite-measure
region `s : Set M` (`g₁.volume s ≠ ⊤`) of a (possibly non-compact) spacetime, whenever two metrics
share the same volume measure `g₁.volume = g₂.volume`, shifting `L_m ↦ L_m + C` leaves the
localized metric-volume action difference over `s` invariant. -/
theorem ugTwoMeasure_setIntegral_shift_invariant [IsManifold I ∞ M] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M]
    (g₁ g₂ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hvol : g₁.volume = g₂.volume) {s : Set M} (hs : g₁.volume s ≠ ⊤) (C : ℝ)
    {R₁ R₂ Lambda Lm₁ Lm₂ : M → ℝ}
    (h1 : IntegrableOn (fun x ↦ R₁ x + 2 * Lambda x + Lm₁ x) s g₁.volume)
    (h2 : IntegrableOn (fun x ↦ R₂ x + 2 * Lambda x + Lm₂ x) s g₂.volume) :
    (∫ x in s, (R₂ x + 2 * Lambda x + (Lm₂ x + C)) ∂g₂.volume) -
        (∫ x in s, (R₁ x + 2 * Lambda x + (Lm₁ x + C)) ∂g₁.volume) =
      (∫ x in s, (R₂ x + 2 * Lambda x + Lm₂ x) ∂g₂.volume) -
        (∫ x in s, (R₁ x + 2 * Lambda x + Lm₁ x) ∂g₁.volume) := by
  have hs2 : g₂.volume s ≠ ⊤ := hvol ▸ hs
  have h1_eq : (fun x ↦ R₁ x + 2 * Lambda x + (Lm₁ x + C)) =
      fun x ↦ (R₁ x + 2 * Lambda x + Lm₁ x) + C := by ext x; ring
  have h2_eq : (fun x ↦ R₂ x + 2 * Lambda x + (Lm₂ x + C)) =
      fun x ↦ (R₂ x + 2 * Lambda x + Lm₂ x) + C := by ext x; ring
  rw [h1_eq, h2_eq, integral_add h1 (integrableOn_const (hs := hs)),
    integral_add h2 (integrableOn_const (hs := hs2)),
    setIntegral_const, setIntegral_const, hvol]
  ring

/-- **Covariant shift compensation for `ugTwoMeasureAction` (`main.tex` L512)**: on any oriented
boundaryless smooth 4-manifold, the simultaneous shift `(Λ, L_m) ↦ (Λ - C / 2, L_m + C)` leaves
`ugTwoMeasureAction g o R_scal Lambda Lm A` strictly invariant for any continuous `Λ` and any
compactly supported `C¹` 3-form `A` (by Stokes' theorem, without requiring finite total volume). -/
theorem ugTwoMeasureAction_shift_compensation [BoundarylessManifold I M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (C : ℝ)
    {R_scal Lambda Lm : M → ℝ} (hLambda : Continuous Lambda)
    {A : RoughForm I M ℝ 3} (hA : IsSmoothForm I 1 A)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin 3]→L[ℝ] ℝ) A)) :
    ugTwoMeasureAction g o R_scal (fun x ↦ Lambda x - C / 2) (fun x ↦ Lm x + C) A =
      ugTwoMeasureAction g o R_scal Lambda Lm A := by
  have hvol_eq : (fun x ↦ R_scal x + 2 * (Lambda x - C / 2) + (Lm x + C)) =
      fun x ↦ R_scal x + 2 * Lambda x + Lm x := by ext x; ring
  have hdA : IsSmoothForm I 0 (TauCeti.mextDeriv A) := hA.continuous_mextDeriv
  have hcdA : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) (TauCeti.mextDeriv A)) :=
    A.isCompact_tsupport_mextDeriv hc
  let φ₁ : RoughForm I M ℝ 4 := fun x ↦ (2 * Lambda x) • TauCeti.mextDeriv A x
  let φ₂ : RoughForm I M ℝ 4 := (-C) • TauCeti.mextDeriv A
  have hsplit : (fun x ↦ (2 * (Lambda x - C / 2)) • TauCeti.mextDeriv A x :
      RoughForm I M ℝ 4) = φ₁ + φ₂ := by
    ext x v
    simp only [φ₁, φ₂, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  have h2L : ContMDiff I 𝓘(ℝ, ℝ) 0 (fun x ↦ 2 * Lambda x) :=
    contMDiff_zero_iff.2 (continuous_const.mul hLambda)
  have hc₁ : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) φ₁) :=
    hcdA.of_isClosed_subset (isClosed_tsupport _)
      (_root_.tsupport_smul_subset_right (fun x ↦ 2 * Lambda x)
        (show M → E [⋀^Fin 4]→L[ℝ] ℝ from TauCeti.mextDeriv A))
  have hc₂ : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) φ₂) :=
    hcdA.of_isClosed_subset (isClosed_tsupport _)
      (_root_.tsupport_smul_subset_right (fun _ ↦ -C)
        (show M → E [⋀^Fin 4]→L[ℝ] ℝ from TauCeti.mextDeriv A))
  rw [ugTwoMeasureAction_def, ugTwoMeasureAction_def, hvol_eq, hsplit,
    TauCeti.integralTopForm_add o (hdA.fun_smul h2L) (hdA.smul (-C)) hc₁ hc₂,
    TauCeti.integralTopForm_smul, TauCeti.integralTopForm_mextDeriv_eq_zero o hA hc,
    mul_zero, add_zero]

/-- **Shift invariance of the `δA`-variation of `ugTwoMeasureAction`**: under `Λ ↦ Λ - C / 2`,
the `δA`-variation `-∫_M (2 Λ) d(δA)` of `ugTwoMeasureAction` is unchanged for every compactly
supported `C¹` 3-form perturbation `δA` (by Stokes' theorem, without compact support on `A`). -/
theorem ugTwoMeasure_deltaA_shift_invariant [BoundarylessManifold I M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (C : ℝ)
    {Lambda : M → ℝ} (hLambda : Continuous Lambda)
    {δA : RoughForm I M ℝ 3} (hδA : IsSmoothForm I 1 δA)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin 3]→L[ℝ] ℝ) δA)) :
    -TauCeti.integralTopForm o (fun x ↦ (2 * (Lambda x - C / 2)) • TauCeti.mextDeriv δA x) =
      -TauCeti.integralTopForm o (fun x ↦ (2 * Lambda x) • TauCeti.mextDeriv δA x) := by
  have hdδA : IsSmoothForm I 0 (TauCeti.mextDeriv δA) := hδA.continuous_mextDeriv
  have hcdδA : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) (TauCeti.mextDeriv δA)) :=
    δA.isCompact_tsupport_mextDeriv hc
  let φ₁ : RoughForm I M ℝ 4 := fun x ↦ (2 * Lambda x) • TauCeti.mextDeriv δA x
  let φ₂ : RoughForm I M ℝ 4 := (-C) • TauCeti.mextDeriv δA
  have hsplit : (fun x ↦ (2 * (Lambda x - C / 2)) • TauCeti.mextDeriv δA x :
      RoughForm I M ℝ 4) = φ₁ + φ₂ := by
    ext x v
    simp only [φ₁, φ₂, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  have h2L : ContMDiff I 𝓘(ℝ, ℝ) 0 (fun x ↦ 2 * Lambda x) :=
    contMDiff_zero_iff.2 (continuous_const.mul hLambda)
  have hc₁ : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) φ₁) :=
    hcdδA.of_isClosed_subset (isClosed_tsupport _)
      (_root_.tsupport_smul_subset_right (fun x ↦ 2 * Lambda x)
        (show M → E [⋀^Fin 4]→L[ℝ] ℝ from TauCeti.mextDeriv δA))
  have hc₂ : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) φ₂) :=
    hcdδA.of_isClosed_subset (isClosed_tsupport _)
      (_root_.tsupport_smul_subset_right (fun _ ↦ -C)
        (show M → E [⋀^Fin 4]→L[ℝ] ℝ from TauCeti.mextDeriv δA))
  rw [hsplit, TauCeti.integralTopForm_add o (hdδA.fun_smul h2L) (hdδA.smul (-C)) hc₁ hc₂,
    TauCeti.integralTopForm_smul, TauCeti.integralTopForm_mextDeriv_eq_zero o hδA hc,
    mul_zero, add_zero]

end TwoMeasureUnimodular

/-! ### 2. PLCB Unimodular Action & Constraint (`main.tex` Eqs. `(6.15)`–`(6.16)`) -/

section PLCBUnimodular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **PLCB Unimodular Gravity action (`\eqref{eq:unimodular}`, Eq. `(6.15)`)**:
`S = ∫_{M × ℝ₊ × S²} (R + 2 Λ + L_m) P dλ dΩ dV_g`. -/
def ugPLCBAction (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (R_scal Lambda Lm : M → ℝ) (P : M → RadialSphere → ℝ) : ℝ :=
  ∫ z : M × RadialSphere, (R_scal z.1 + 2 * Lambda z.1 + Lm z.1) * P z.1 z.2
    ∂(g.volume.prod (tetradProductMeasure 3))

theorem ugPLCBAction_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (R_scal Lambda Lm : M → ℝ) (P : M → RadialSphere → ℝ) :
    ugPLCBAction g R_scal Lambda Lm P =
      ∫ z : M × RadialSphere, (R_scal z.1 + 2 * Lambda z.1 + Lm z.1) * P z.1 z.2
        ∂(g.volume.prod (tetradProductMeasure 3)) := by rfl

/-- **PLCB Unimodular Gravity constraint functional (`\eqref{eq:constraint}`, Eq. `(6.16)`)**:
`∫_M ⟨Λ(x)⟩_L ∂g.volume = ∫_{M × ℝ₊ × S²} Λ(x) P(x, λ, k) dλ dΩ dV_g`. -/
def ugPLCBConstraint (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Lambda : M → ℝ) (P : M → RadialSphere → ℝ) : ℝ :=
  ∫ z : M × RadialSphere, Lambda z.1 * P z.1 z.2 ∂(g.volume.prod (tetradProductMeasure 3))

theorem ugPLCBConstraint_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Lambda : M → ℝ) (P : M → RadialSphere → ℝ) :
    ugPLCBConstraint g Lambda P =
      ∫ z : M × RadialSphere, Lambda z.1 * P z.1 z.2
        ∂(g.volume.prod (tetradProductMeasure 3)) := by rfl

private theorem sigmaFinite_tetradProd : SigmaFinite (tetradProductMeasure 3) := by
  have hIoi : SigmaFinite (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume) := by
    refine SigmaFinite.of_map _ continuous_subtype_val.aemeasurable ?_
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap]; infer_instance
  rw [tetradProductMeasure_def]; infer_instance

/-- Fubini reduction of `ugPLCBAction` to `∫_M (R + 2 Λ + L_m) χ ∂g.volume`. -/
theorem ugPLCBAction_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (R_scal Lambda Lm : M → ℝ) {P : M → RadialSphere → ℝ}
    (h_int : Integrable (fun z : M × RadialSphere ↦
        (R_scal z.1 + 2 * Lambda z.1 + Lm z.1) * P z.1 z.2)
      (g.volume.prod (tetradProductMeasure 3))) :
    ugPLCBAction g R_scal Lambda Lm P =
      ∫ x, (R_scal x + 2 * Lambda x + Lm x) * gravitationalStateDensity P x ∂g.volume := by
  have _ : SigmaFinite (tetradProductMeasure 3) := sigmaFinite_tetradProd
  rw [ugPLCBAction_def, integral_prod _ h_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [integral_const_mul, gravitationalStateDensity_def]

/-- Fubini reduction of `ugPLCBConstraint` to `∫_M Λ χ ∂g.volume`. -/
theorem ugPLCBConstraint_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Lambda : M → ℝ) {P : M → RadialSphere → ℝ}
    (h_int : Integrable (fun z : M × RadialSphere ↦ Lambda z.1 * P z.1 z.2)
      (g.volume.prod (tetradProductMeasure 3))) :
    ugPLCBConstraint g Lambda P =
      ∫ x, Lambda x * gravitationalStateDensity P x ∂g.volume := by
  have _ : SigmaFinite (tetradProductMeasure 3) := sigmaFinite_tetradProd
  rw [ugPLCBConstraint_def, integral_prod _ h_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [integral_const_mul, gravitationalStateDensity_def]

/-- **Constrained `δP` variation of `\eqref{eq:constraint}` (`main.tex` L524)**:
varying `P ↦ P + δP` under zero-mean state variations `∫_M δχ dV_g = 0` forces `Λ` to be constant
on `M`. -/
theorem ugPLCB_deltaP_const_lambda [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Lambda : M → ℝ} (hLambda : Continuous Lambda)
    (hstat : ∀ δP : M → RadialSphere → ℝ,
      Integrable (fun z : M × RadialSphere ↦ Lambda z.1 * δP z.1 z.2)
        (g.volume.prod (tetradProductMeasure 3)) →
      Continuous (gravitationalStateDensity δP) →
      HasCompactSupport (gravitationalStateDensity δP) →
      ∫ x, gravitationalStateDensity δP x ∂g.volume = 0 →
      ugPLCBConstraint g Lambda δP = 0)
    (x y : M) : Lambda x = Lambda y := by
  refine eq_const_of_volumeConstrained_scalarVariation g hLambda (fun δχ hcont hsupp h0 ↦ ?_) x y
  obtain ⟨δP, -, hχ_eq, hprod⟩ := exists_plcbDensity_of_scalar g δχ
  have hint : Integrable (fun z : M × RadialSphere ↦ Lambda z.1 * δP z.1 z.2)
      (g.volume.prod (tetradProductMeasure 3)) :=
    hprod Lambda ((hLambda.mul hcont).integrable_of_hasCompactSupport hsupp.mul_left)
  have hres := hstat δP hint (hχ_eq.symm ▸ hcont) (hχ_eq.symm ▸ hsupp) (hχ_eq.symm ▸ h0)
  rw [ugPLCBConstraint_eq g Lambda hint, hχ_eq] at hres
  exact hres

/-- **Volume-constrained `δΛ` variation (`main.tex` L524)**: if `P` is fiberwise integrable so
compactly supported scalars pair integrably with `P`, and `ugPLCBConstraint g δΛ P = 0` for every
compactly supported continuous `δΛ` with `∫_M δΛ dV_g = 0`, then `χ = gravitationalStateDensity P`
is constant on `M`. -/
theorem ugPLCB_deltaLambda_const_chi [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {P : M → RadialSphere → ℝ}
    (hχ_cont : Continuous (gravitationalStateDensity P))
    (hP_int : ∀ δLambda : M → ℝ, Continuous δLambda → HasCompactSupport δLambda →
      Integrable (fun z : M × RadialSphere ↦ δLambda z.1 * P z.1 z.2)
        (g.volume.prod (tetradProductMeasure 3)))
    (hstat : ∀ δLambda : M → ℝ, Continuous δLambda → HasCompactSupport δLambda →
      ∫ x, δLambda x ∂g.volume = 0 → ugPLCBConstraint g δLambda P = 0)
    (x y : M) : gravitationalStateDensity P x = gravitationalStateDensity P y := by
  refine eq_const_of_volumeConstrained_scalarVariation g hχ_cont
    (fun δLambda hcont hsupp h0 ↦ ?_) x y
  have hres := hstat δLambda hcont hsupp h0
  rw [ugPLCBConstraint_eq g δLambda (hP_int δLambda hcont hsupp)] at hres
  simpa only [mul_comm] using hres

/-- **PLCB two-measure Unimodular Gravity action**: combining the metric volume action with the
PLCB constraint Lagrange term `∫_M (R + 2 Λ + L_m) dV_g - 2 ∫_M Λ P dV_g dλ dΩ`. -/
def ugPLCBTwoMeasureAction (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (R_scal Lambda Lm : M → ℝ) (P : M → RadialSphere → ℝ) : ℝ :=
  (∫ x, (R_scal x + 2 * Lambda x + Lm x) ∂g.volume) - 2 * ugPLCBConstraint g Lambda P

theorem ugPLCBTwoMeasureAction_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (R_scal Lambda Lm : M → ℝ) (P : M → RadialSphere → ℝ) :
    ugPLCBTwoMeasureAction g R_scal Lambda Lm P =
      (∫ x, (R_scal x + 2 * Lambda x + Lm x) ∂g.volume) - 2 * ugPLCBConstraint g Lambda P := by
  rfl

/-- **Two-measure PLCB `δP` stationarity**: volume-constrained variations `δP` of
`ugPLCBTwoMeasureAction` enforce `Λ = const` on `M`. -/
theorem ugPLCBTwoMeasure_deltaP_const_lambda [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Lambda : M → ℝ} (hLambda : Continuous Lambda)
    (hstat : ∀ δP : M → RadialSphere → ℝ,
      Integrable (fun z : M × RadialSphere ↦ Lambda z.1 * δP z.1 z.2)
        (g.volume.prod (tetradProductMeasure 3)) →
      Continuous (gravitationalStateDensity δP) →
      HasCompactSupport (gravitationalStateDensity δP) →
      ∫ x, gravitationalStateDensity δP x ∂g.volume = 0 →
      -2 * ugPLCBConstraint g Lambda δP = 0)
    (x y : M) : Lambda x = Lambda y := by
  refine ugPLCB_deltaP_const_lambda g hLambda (fun δP hint hcont hsupp h0 ↦ ?_) x y
  have h := hstat δP hint hcont hsupp h0
  linarith

/-- **Two-measure PLCB `δΛ` stationarity**: unconstrained compactly supported `δΛ` variations
of `ugPLCBTwoMeasureAction` force `gravitationalStateDensity P = 1` everywhere on `M`. -/
theorem ugPLCBTwoMeasure_deltaLambda_ratio_one [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {P : M → RadialSphere → ℝ}
    (hχ_cont : Continuous (gravitationalStateDensity P))
    (hP_int : ∀ δLambda : M → ℝ, Continuous δLambda → HasCompactSupport δLambda →
      Integrable (fun z : M × RadialSphere ↦ δLambda z.1 * P z.1 z.2)
        (g.volume.prod (tetradProductMeasure 3)))
    (hstat : ∀ δLambda : M → ℝ, Continuous δLambda → HasCompactSupport δLambda →
      (∫ x, 2 * δLambda x ∂g.volume) - 2 * ugPLCBConstraint g δLambda P = 0)
    (x : M) : gravitationalStateDensity P x = 1 := by
  refine eq_one_of_forall_integral_mul_eq_zero g hχ_cont (fun δLambda hcont hsupp ↦ ?_) x
  have hs := hstat δLambda hcont hsupp
  rwa [ugPLCBConstraint_eq g δLambda (hP_int δLambda hcont hsupp), ← integral_const_mul,
    show (fun y ↦ 2 * (δLambda y * gravitationalStateDensity P y)) =
      fun y ↦ (2 * δLambda y) * gravitationalStateDensity P y by ext y; ring] at hs

end PLCBUnimodular

/-! ### 3. Counterexample to Literal Unconstrained `(6.15)`–`(6.16)` Variation
(`README.md`, `## Formalization Notes`, Item 3) -/

section LiteralUGCounterexample

private def unitRadialShell (q : RadialSphere) : ℝ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (4 * Real.pi)⁻¹) q.1.1

private theorem unitRadialShell_nonneg (q : RadialSphere) : 0 ≤ unitRadialShell q := by
  dsimp only [unitRadialShell]
  by_cases h : q.1.1 ∈ Set.Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem h]; positivity
  · rw [Set.indicator_of_notMem h]

private theorem sigmaFinite_comap_Ioi_ug :
    SigmaFinite (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume) := by
  refine SigmaFinite.of_map _ continuous_subtype_val.aemeasurable ?_
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap]; infer_instance

private theorem integral_radial_indicator_tetrad {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Integrable (fun q : RadialSphere ↦
        (Set.Ioc a b).indicator (fun _ ↦ c) q.1.1) (tetradProductMeasure 3) ∧
      ∫ q : RadialSphere,
          (Set.Ioc a b).indicator (fun _ ↦ c) q.1.1 ∂tetradProductMeasure 3 =
        (4 * Real.pi) * (c * (b - a)) := by
  let μIoi : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
  have _ : SigmaFinite μIoi := sigmaFinite_comap_Ioi_ug
  let f_rad : Set.Ioi (0 : ℝ) → ℝ := fun lam ↦ (Set.Ioc a b).indicator (fun _ ↦ c) lam.1
  have hf_full : Integrable ((Set.Ioc a b).indicator (fun _ ↦ c)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hf_rad : Integrable f_rad μIoi :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hf_full.integrableOn
  have h1_sph : Integrable (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ))
      (sphericalSurfaceMeasure 3) := integrable_const 1
  have hprod_eq : (fun q : RadialSphere ↦ (Set.Ioc a b).indicator (fun _ ↦ c) q.1.1) =
      fun q : RadialSphere ↦ f_rad q.1 * (1 : ℝ) := by
    ext q; dsimp only [f_rad]; rw [mul_one]
  refine ⟨by rw [tetradProductMeasure_def, hprod_eq]; exact hf_rad.mul_prod h1_sph, ?_⟩
  have hsub : Set.Ioc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_le_of_lt ha ht.1
  rw [tetradProductMeasure_def, hprod_eq, integral_prod_mul f_rad (fun _ ↦ (1 : ℝ))]
  dsimp only [f_rad]
  rw [integral_subtype_comap measurableSet_Ioi (fun y ↦ (Set.Ioc a b).indicator (fun _ ↦ c) y),
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
    setIntegral_const, Real.volume_real_Ioc_of_le hab, integral_const, Measure.real_def,
    sphericalSurfaceMeasure_univ_fin3_toReal, smul_eq_mul, smul_eq_mul, mul_one]
  ring

private theorem integrable_unitRadialShell :
    Integrable unitRadialShell (tetradProductMeasure 3) ∧
      ∫ q : RadialSphere, unitRadialShell q ∂tetradProductMeasure 3 = 1 := by
  have h := integral_radial_indicator_tetrad (c := (4 * Real.pi)⁻¹) le_rfl zero_le_one
  refine ⟨h.1, ?_⟩
  rw [show ∫ q : RadialSphere, unitRadialShell q ∂tetradProductMeasure 3 =
    (4 * Real.pi) * ((4 * Real.pi)⁻¹ * (1 - 0)) from h.2]
  field_simp [Real.pi_ne_zero]; norm_num

/-- **Explicit 4D Minkowski counterexample to unconstrained `δΛ` in literal `(6.15)`–`(6.16)`**
(see `README.md`, `## Formalization Notes`, Item 3): on `MinkowskiSpace 3`, let
`P(x, λ, k) = χ(x) · unitRadialShell(λ, k)` with strictly positive smooth non-constant
`χ(x) = 1 + exp(-(x₀² + ‖x⃗‖²))` (`χ(0) = 2 ≠ χ(p₁)`). For *every* compactly supported continuous
`δΛ`, the unconstrained `δΛ`-variation of `ugPLCBAction - 2 * ugPLCBConstraint` vanishes
identically (`= 0`) even though `χ` is non-constant. -/
theorem exists_ugLiteral_stationarity_without_const_chi :
    let F := MinkowskiSpace 3
    let I₀ := 𝓘(ℝ, F)
    let g := minkowskiMetric 3
    ∃ (P : F → RadialSphere → ℝ) (x₀ x₁ : F),
      (∀ x q, 0 ≤ P x q) ∧
      (∀ x, 0 < gravitationalStateDensity P x) ∧
      ContMDiff I₀ 𝓘(ℝ) ∞ (gravitationalStateDensity P) ∧
      (∀ δLambda : F → ℝ, Continuous δLambda → HasCompactSupport δLambda →
        Integrable (fun z : F × RadialSphere ↦ δLambda z.1 * P z.1 z.2)
          (g.volume.prod (tetradProductMeasure 3))) ∧
      (∀ δLambda : F → ℝ, Continuous δLambda → HasCompactSupport δLambda →
        ugPLCBAction g (fun _ ↦ 0) δLambda (fun _ ↦ 0) P -
          2 * ugPLCBConstraint g δLambda P = 0) ∧
      gravitationalStateDensity P x₀ ≠ gravitationalStateDensity P x₁ := by
  let F := MinkowskiSpace 3
  let I₀ := 𝓘(ℝ, F)
  let g := minkowskiMetric 3
  let c₀ : F →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let sqSum : F → ℝ := fun x ↦ c₀ x ^ 2 + ∑ i : Fin 3, x.2 i ^ 2
  let χ : F → ℝ := fun x ↦ 1 + Real.exp (-sqSum x)
  let P : F → RadialSphere → ℝ := fun x q ↦ χ x * unitRadialShell q
  obtain ⟨hunit_int, hunit_one⟩ := integrable_unitRadialShell
  have hχ_eq : gravitationalStateDensity P = χ := by
    ext x; rw [gravitationalStateDensity_def]; dsimp only [P]
    rw [integral_const_mul, hunit_one, mul_one]
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have hsq_cd : ContDiff ℝ ∞ sqSum := by
      have h0 : ContDiff ℝ ∞ (fun x : F ↦ c₀ x ^ 2) := c₀.contDiff.pow 2
      have h1 : ContDiff ℝ ∞ (fun x : F ↦ ∑ i : Fin 3, x.2 i ^ 2) :=
        ContDiff.sum fun i _ ↦
          (((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ _)).contDiff).pow 2
      exact h0.add h1
    exact contDiff_const.add (Real.contDiff_exp.comp hsq_cd.neg)
  have hP_nn : ∀ x q, 0 ≤ P x q := fun x q ↦ by
    dsimp only [P, χ]; exact mul_nonneg (by positivity) (unitRadialShell_nonneg q)
  have hχ_pos : ∀ x, 0 < gravitationalStateDensity P x := fun x ↦ by
    rw [hχ_eq]; dsimp only [χ]; positivity
  have hP_int : ∀ δLambda : F → ℝ, Continuous δLambda → HasCompactSupport δLambda →
      Integrable (fun z : F × RadialSphere ↦ δLambda z.1 * P z.1 z.2)
        (g.volume.prod (tetradProductMeasure 3)) := fun δLambda hcont hsupp ↦ by
    have hδχ_int : Integrable (fun x : F ↦ δLambda x * χ x) g.volume :=
      (hcont.mul hχ_cd.continuous).integrable_of_hasCompactSupport hsupp.mul_right
    rw [show (fun z : F × RadialSphere ↦ δLambda z.1 * P z.1 z.2) =
        fun z ↦ (δLambda z.1 * χ z.1) * unitRadialShell z.2 by ext z; dsimp only [P]; ring]
    exact hδχ_int.mul_prod hunit_int
  have hstat : ∀ δLambda : F → ℝ, Continuous δLambda → HasCompactSupport δLambda →
      ugPLCBAction g (fun _ ↦ 0) δLambda (fun _ ↦ 0) P -
        2 * ugPLCBConstraint g δLambda P = 0 := fun δLambda hcont hsupp ↦ by
    have h1 := hP_int δLambda hcont hsupp
    have h2 : Integrable (fun z : F × RadialSphere ↦
        ((0 : ℝ) + 2 * δLambda z.1 + (0 : ℝ)) * P z.1 z.2)
        (g.volume.prod (tetradProductMeasure 3)) := by
      have : (fun z : F × RadialSphere ↦ ((0 : ℝ) + 2 * δLambda z.1 + (0 : ℝ)) * P z.1 z.2) =
          fun z ↦ (2 * δLambda z.1) * P z.1 z.2 := by ext z; ring
      rw [this]
      exact hP_int (fun x ↦ 2 * δLambda x) (continuous_const.mul hcont) hsupp.mul_left
    rw [ugPLCBAction_eq g (fun _ ↦ 0) δLambda (fun _ ↦ 0) h2,
      ugPLCBConstraint_eq g δLambda h1, ← integral_const_mul]
    refine sub_eq_zero.2 (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    ring
  let x₀ : F := ((0 : ℝ), 0)
  let x₁ : F := ((1 : ℝ), 0)
  have hne : gravitationalStateDensity P x₀ ≠ gravitationalStateDensity P x₁ := by
    rw [hχ_eq]
    intro heq
    have h0 : sqSum x₀ = 0 := by
      change (0 : ℝ) ^ 2 + ∑ i : Fin 3, (0 : EuclideanSpace ℝ (Fin 3)) i ^ 2 = 0
      simp
    have h1 : sqSum x₁ = 1 := by
      change (1 : ℝ) ^ 2 + ∑ i : Fin 3, (0 : EuclideanSpace ℝ (Fin 3)) i ^ 2 = 1
      simp
    have hexp : Real.exp (-1 : ℝ) = 1 := by
      have h : 1 + Real.exp (-sqSum x₀) = 1 + Real.exp (-sqSum x₁) := heq
      rw [h0, h1, neg_zero, Real.exp_zero] at h
      linarith
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  exact ⟨P, x₀, x₁, hP_nn, hχ_pos, hχ_eq ▸ contMDiff_iff_contDiff.2 hχ_cd, hP_int, hstat, hne⟩

end LiteralUGCounterexample

/-! ### 4. PLCB State Non-Uniqueness (`main.tex` L526) -/

section StateNonUniqueness

/-- **Infinite annular family of PLCB coordinate weights (`main.tex` L526)**: for any scale
`r ∈ (0, 1)` and base density `χ₀ > 0`, `annularStateDensity r χ₀` concentrates uniformly on the
radial shell `λ ∈ (1 - r, 1 + r]` normalized so that:
- `gravitationalStateDensity = χ₀` for every `r`, and
- `lightConeExpectation = χ₀ • F.timelike` (independent of `r`),
while distinct radii `0 < r₁ < r₂ < 1` give genuinely distinct PLCB measures on
`PastLightConeFiber τ x`. -/
def annularStateDensity (r χ₀ : ℝ) (q : RadialSphere) : ℝ :=
  (Set.Ioc (1 - r) (1 + r)).indicator (fun _ ↦ χ₀ / (8 * Real.pi * r)) q.1.1

theorem annularStateDensity_def (r χ₀ : ℝ) (q : RadialSphere) :
    annularStateDensity r χ₀ q =
      (Set.Ioc (1 - r) (1 + r)).indicator (fun _ ↦ χ₀ / (8 * Real.pi * r)) q.1.1 := by rfl

theorem annularStateDensity_nonneg {r χ₀ : ℝ} (hr : 0 < r) (hχ₀ : 0 ≤ χ₀) (q : RadialSphere) :
    0 ≤ annularStateDensity r χ₀ q := by
  dsimp only [annularStateDensity]
  by_cases h : q.1.1 ∈ Set.Ioc (1 - r) (1 + r)
  · rw [Set.indicator_of_mem h]; positivity
  · rw [Set.indicator_of_notMem h]

theorem annularStateDensity_measurable (r χ₀ : ℝ) :
    Measurable (annularStateDensity r χ₀) := by
  have h1 : Measurable (fun q : RadialSphere ↦ (q.1.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  exact (measurable_const.indicator measurableSet_Ioc).comp h1

private theorem integral_Ioi_mul_annular (r c : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ lam in Set.Ioi (0 : ℝ),
        lam * (Set.Ioc (1 - r) (1 + r)).indicator (fun _ ↦ c) lam = c * (2 * r) := by
  have hsub : Set.Ioc (1 - r) (1 + r) ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ by
    have h1 : 1 - r < t := ht.1; change 0 < t; linarith
  have heq : (fun lam : ℝ ↦ lam * (Set.Ioc (1 - r) (1 + r)).indicator (fun _ ↦ c) lam) =
      (Set.Ioc (1 - r) (1 + r)).indicator (fun lam ↦ c * lam) := by
    ext lam; by_cases h : lam ∈ Set.Ioc (1 - r) (1 + r)
    · simp [Set.indicator_of_mem h, mul_comm]
    · simp [Set.indicator_of_notMem h]
  rw [heq, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
    ← intervalIntegral.integral_of_le (by linarith : 1 - r ≤ 1 + r),
    intervalIntegral.integral_const_mul, integral_id]
  have halg : c * (((1 + r) ^ 2 - (1 - r) ^ 2) / 2) = c * (2 * r) := by ring
  exact halg

private theorem integrable_annular_tetrad {r χ₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Integrable (annularStateDensity r χ₀) (tetradProductMeasure 3) ∧
      ∫ q : RadialSphere, annularStateDensity r χ₀ q ∂tetradProductMeasure 3 = χ₀ := by
  have h := integral_radial_indicator_tetrad (c := χ₀ / (8 * Real.pi * r))
    (by linarith : 0 ≤ 1 - r) (by linarith : 1 - r ≤ 1 + r)
  refine ⟨h.1, ?_⟩
  rw [show ∫ q : RadialSphere, annularStateDensity r χ₀ q ∂tetradProductMeasure 3 =
    (4 * Real.pi) * ((χ₀ / (8 * Real.pi * r)) * ((1 + r) - (1 - r))) from h.2]
  field_simp [hr0.ne', Real.pi_ne_zero]; ring

private theorem integral_mul_lambda_annular {r χ₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Integrable (fun q : RadialSphere ↦ q.1.1 * annularStateDensity r χ₀ q)
      (tetradProductMeasure 3) ∧
      ∫ q : RadialSphere, q.1.1 * annularStateDensity r χ₀ q ∂tetradProductMeasure 3 = χ₀ := by
  let μIoi : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
  have _ : SigmaFinite μIoi := sigmaFinite_comap_Ioi_ug
  let f_rad : Set.Ioi (0 : ℝ) → ℝ :=
    fun lam ↦ lam.1 * (Set.Ioc (1 - r) (1 + r)).indicator (fun _ ↦ χ₀ / (8 * Real.pi * r)) lam.1
  have hf_full : Integrable (fun y : ℝ ↦ y *
      (Set.Ioc (1 - r) (1 + r)).indicator (fun _ ↦ χ₀ / (8 * Real.pi * r)) y) volume := by
    have heq : (fun y : ℝ ↦ y *
        (Set.Ioc (1 - r) (1 + r)).indicator (fun _ ↦ χ₀ / (8 * Real.pi * r)) y) =
        (Set.Ioc (1 - r) (1 + r)).indicator (fun y ↦ (χ₀ / (8 * Real.pi * r)) * y) := by
      ext y; by_cases hy : y ∈ Set.Ioc (1 - r) (1 + r)
      · simp [Set.indicator_of_mem hy, mul_comm]
      · simp [Set.indicator_of_notMem hy]
    rw [heq, integrable_indicator_iff measurableSet_Ioc]
    exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hf_rad : Integrable f_rad μIoi :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hf_full.integrableOn
  have h1_sph : Integrable (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ))
      (sphericalSurfaceMeasure 3) := integrable_const 1
  have hprod_eq : (fun q : RadialSphere ↦ q.1.1 * annularStateDensity r χ₀ q) =
      fun q : RadialSphere ↦ f_rad q.1 * (1 : ℝ) := by
    ext q; simp [annularStateDensity, f_rad]
  refine ⟨by rw [tetradProductMeasure_def, hprod_eq]; exact hf_rad.mul_prod h1_sph, ?_⟩
  rw [tetradProductMeasure_def, hprod_eq, integral_prod_mul f_rad (fun _ ↦ (1 : ℝ))]
  dsimp only [f_rad]
  rw [integral_subtype_comap measurableSet_Ioi
      (fun y ↦ y * (Set.Ioc (1 - r) (1 + r)).indicator (fun _ ↦ χ₀ / (8 * Real.pi * r)) y),
    integral_Ioi_mul_annular r (χ₀ / (8 * Real.pi * r)) hr0 hr1, integral_const, Measure.real_def,
    sphericalSurfaceMeasure_univ_fin3_toReal, smul_eq_mul, mul_one]
  field_simp [hr0.ne', Real.pi_ne_zero]; ring

/-- Constant state-density property of `annularStateDensity`:
`∫_{ℝ₊ × S²} annularStateDensity r χ₀ = χ₀` for every `0 < r < 1`. -/
theorem gravitationalStateDensity_annularStateDensity {X : Type*} (r : ℝ) (χ : X → ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (x : X) :
    gravitationalStateDensity (fun y q ↦ annularStateDensity r (χ y) q) x = χ x := by
  rw [gravitationalStateDensity_def]
  exact (integrable_annular_tetrad hr0 hr1).2

/-- Expectation vector of `annularStateDensity`:
`⟨n⟩ = χ₀ • F.timelike` for every `0 < r < 1` (independent of `r`). -/
theorem lightConeExpectation_annularStateDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {r χ₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hχ₀ : 0 ≤ χ₀) :
    lightConeExpectation (densityToFiberMeasure F hg (annularStateDensity r χ₀)) =
      χ₀ • F.timelike := by
  let P := annularStateDensity r χ₀
  have hP_nn : ∀ q, 0 ≤ P q := annularStateDensity_nonneg hr0 hχ₀
  have hP_meas : Measurable P := annularStateDensity_measurable r χ₀
  obtain ⟨hint_lam, hmean⟩ := integral_mul_lambda_annular (χ₀ := χ₀) hr0 hr1
  have hvec_int : Integrable
      (fun q : RadialSphere ↦ P q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1))
      (tetradProductMeasure 3) := by
    let C : ℝ := ‖tangentSpaceCastModel I x F.timelike‖ +
      ∑ i : Fin 3, ‖tangentSpaceCastModel I x (F.spacelike i)‖
    refine Integrable.mono' (hint_lam.const_mul C)
      (hP_meas.aestronglyMeasurable.smul ((tangentSpaceCastModel I x).continuous.comp
        (continuous_induced_dom.comp (F.tetradHomeomorph hg).continuous)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hP_nn q)]
    have hle : ‖tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)‖ ≤ q.1.1 * C := by
      have hsph := mem_sphere_zero_iff_norm.1 q.2.2
      rw [F.nullVector_def, map_smul, map_add, map_sum, norm_smul, Real.norm_of_nonneg q.1.2.le]
      refine mul_le_mul_of_nonneg_left ?_ q.1.2.le
      calc ‖tangentSpaceCastModel I x F.timelike +
              ∑ i : Fin 3, tangentSpaceCastModel I x (q.2.1 i • F.spacelike i)‖
          ≤ ‖tangentSpaceCastModel I x F.timelike‖ +
              ‖∑ i : Fin 3, tangentSpaceCastModel I x (q.2.1 i • F.spacelike i)‖ :=
            norm_add_le _ _
        _ ≤ ‖tangentSpaceCastModel I x F.timelike‖ +
              ∑ i : Fin 3, ‖tangentSpaceCastModel I x (q.2.1 i • F.spacelike i)‖ :=
            add_le_add le_rfl (norm_sum_le _ _)
        _ ≤ C := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [map_smul, norm_smul]
            exact mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le q.2.1 i).trans hsph.le)
    calc P q * ‖tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)‖
        ≤ P q * (q.1.1 * C) := mul_le_mul_of_nonneg_left hle (hP_nn q)
      _ = C * (q.1.1 * P q) := by ring
  rw [lightConeExpectation_tetrad F hg hP_nn hP_meas]
  apply (tangentSpaceCastModel I x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul]
  let b := Module.finBasis ℝ E
  apply b.ext_elem; intro m
  let covec : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) m).comp b.equivFunL.toContinuousLinearMap
  have hcomp := covec.integral_comp_comm hvec_int
  change covec (∫ q : RadialSphere, P q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)
      ∂tetradProductMeasure 3) =
    b.repr (χ₀ • tangentSpaceCastModel I x F.timelike) m
  rw [← hcomp]
  let covecT : TangentSpace I x →L[ℝ] ℝ :=
    covec.comp (tangentSpaceCastModel I x).toContinuousLinearMap
  have hsplit : (fun q : RadialSphere ↦
      covec (P q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1))) =
      fun q ↦ (q.1.1 * P q) * covecT F.timelike +
        ∑ i : Fin 3, ((q.1.1 * P q) * q.2.1 i) * covecT (F.spacelike i) := by
    ext q
    rw [map_smul, smul_eq_mul]
    change P q * covecT (F.nullVector q.1.1 q.2.1) = _
    rw [F.covector_apply_nullVector]
    simp only [mul_add, Finset.mul_sum]
    congr 1; · ring
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hs_int : ∀ i : Fin 3, Integrable
      (fun q : RadialSphere ↦ ((q.1.1 * P q) * q.2.1 i) * covecT (F.spacelike i))
      (tetradProductMeasure 3) := fun i ↦ by
    refine Integrable.mono' (hint_lam.const_mul |covecT (F.spacelike i)|) ?_
      (Filter.Eventually.of_forall fun q ↦ ?_)
    · have hq2 : Measurable (fun q : RadialSphere ↦ (q.2.1 : EuclideanSpace ℝ (Fin 3)) i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable.comp
          (measurable_subtype_coe.comp measurable_snd)
      exact (((measurable_subtype_coe.comp measurable_fst).mul hP_meas).mul hq2).mul_const
        _ |>.aestronglyMeasurable
    · have hk1 : |q.2.1 i| ≤ 1 := by
        have h := (PiLp.norm_apply_le q.2.1 i).trans (mem_sphere_zero_iff_norm.1 q.2.2).le
        simpa only [Real.norm_eq_abs] using h
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg q.1.2.le (hP_nn q))]
      calc q.1.1 * P q * |q.2.1 i| * |covecT (F.spacelike i)|
          ≤ q.1.1 * P q * 1 * |covecT (F.spacelike i)| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk1 (mul_nonneg q.1.2.le (hP_nn q))) (abs_nonneg _)
        _ = |covecT (F.spacelike i)| * (q.1.1 * annularStateDensity r χ₀ q) := by
            dsimp only [P]; ring
  have hzero_i : ∀ i : Fin 3,
      ∫ q : RadialSphere, ((q.1.1 * P q) * q.2.1 i) * covecT (F.spacelike i)
        ∂tetradProductMeasure 3 = 0 := fun i ↦ by
    let μIoi : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
    have _ : SigmaFinite μIoi := sigmaFinite_comap_Ioi_ug
    have heq : (fun q : RadialSphere ↦ ((q.1.1 * P q) * q.2.1 i) * covecT (F.spacelike i)) =
        fun q ↦ (q.1.1 * (Set.Ioc (1 - r) (1 + r)).indicator (fun _ ↦ χ₀ / (8 * Real.pi * r))
          q.1.1 * covecT (F.spacelike i)) * q.2.1 i := by
      ext q; dsimp only [P, annularStateDensity]; ring
    rw [tetradProductMeasure_def, heq,
      integral_prod_mul (fun lam : Set.Ioi (0 : ℝ) ↦
        lam.1 * (Set.Ioc (1 - r) (1 + r)).indicator (fun _ ↦ χ₀ / (8 * Real.pi * r)) lam.1 *
          covecT (F.spacelike i))
        (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ k.1 i)]
    let L := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
    let e_neg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      { toFun := fun k ↦ ⟨L k.1, by simp [mem_sphere_zero_iff_norm.1 k.2]⟩
        invFun := fun k ↦ ⟨L.symm k.1, by simp [mem_sphere_zero_iff_norm.1 k.2]⟩
        left_inv := fun k ↦ by ext; simp
        right_inv := fun k ↦ by ext; simp
        continuous_toFun := continuous_induced_rng.2 (L.continuous.comp continuous_induced_dom)
        continuous_invFun :=
          continuous_induced_rng.2 (L.symm.continuous.comp continuous_induced_dom) }
    have hmp : MeasurePreserving e_neg (sphericalSurfaceMeasure 3) (sphericalSurfaceMeasure 3) := by
      refine ⟨e_neg.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
      rw [Measure.map_apply e_neg.continuous.measurable hs]
      change (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (e_neg ⁻¹' s) =
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere s
      rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere_apply'
          (hs.preimage e_neg.continuous.measurable),
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere_apply' hs]
      congr 1
      let _ : SMul (Set ℝ) (Set (EuclideanSpace ℝ (Fin 3))) := Set.smul
      have hpre : Set.Ioo (0 : ℝ) 1 • Subtype.val '' (e_neg ⁻¹' s) =
          L ⁻¹' (Set.Ioo (0 : ℝ) 1 • Subtype.val '' s) := by
        refine Set.Subset.antisymm ?_ ?_
        · rintro _ ⟨t, ht, _, ⟨k, hks, rfl⟩, rfl⟩
          exact ⟨t, ht, (e_neg k).1, ⟨e_neg k, hks, rfl⟩, (map_smul L t k.1).symm⟩
        · rintro y ⟨t, ht, _, ⟨u, hus, rfl⟩, hLy⟩
          refine ⟨t, ht, (e_neg.symm u).1, ⟨e_neg.symm u, ?_, rfl⟩, ?_⟩
          · simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hus
          · apply L.injective; change L (t • L.symm u.1) = L y
            rw [map_smul, L.apply_symm_apply]; exact hLy
      rw [hpre]; exact L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding _
    have hcomp := hmp.integral_comp e_neg.measurableEmbedding
      (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ k.1 i)
    have hneg : (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (e_neg k).1 i) =
        fun k ↦ -k.1 i := by
      ext k; simp [e_neg, L]
    rw [hneg, integral_neg] at hcomp
    have hs0 : ∫ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (k.1 : EuclideanSpace ℝ (Fin 3)) i ∂sphericalSurfaceMeasure 3 = 0 := by linarith
    rw [hs0, mul_zero]
  rw [hsplit, integral_add (hint_lam.mul_const _) (integrable_finsetSum _ fun i _ ↦ hs_int i),
    integral_finsetSum _ fun i _ ↦ hs_int i, integral_mul_const, hmean]
  simp only [hzero_i, Finset.sum_const_zero, add_zero, map_smul]
  rfl

/-- **Infinite plethora of PLCB measures with identical `χ(x)` and `⟨n⟩(x)` (`main.tex` L526)**:
on any 4D Lorentzian manifold and for any spacetime scalar field `χ : M → ℝ` with `0 < χ x`,
distinct parameters `0 < r₁ < r₂ < 1` yield distinct PLCB probability/state measures `μ₁, μ₂` at
every point `x` that share the exact same state density `χ(x)` and expectation vector
`⟨n⟩ = χ(x) e₀` (in particular normalized probability measures when `χ(x) = 1`). -/
theorem exists_plcbMeasures_same_density_and_expectation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} (F : ∀ x : M, LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {χ : M → ℝ} (hχ : ∀ x, 0 < χ x)
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁2 : r₁ < r₂) (hr₂1 : r₂ < 1) :
    let P₁ : M → RadialSphere → ℝ := fun x q ↦ annularStateDensity r₁ (χ x) q
    let P₂ : M → RadialSphere → ℝ := fun x q ↦ annularStateDensity r₂ (χ x) q
    let μ₁ : ∀ x : M, Measure (PastLightConeFiber τ x) :=
      fun x ↦ densityToFiberMeasure (F x) hg (P₁ x)
    let μ₂ : ∀ x : M, Measure (PastLightConeFiber τ x) :=
      fun x ↦ densityToFiberMeasure (F x) hg (P₂ x)
    (∀ x, fiberStateDensity μ₁ x = χ x) ∧
      (∀ x, fiberStateDensity μ₂ x = χ x) ∧
      (∀ x, lightConeExpectation (μ₁ x) = χ x • (F x).timelike) ∧
      (∀ x, lightConeExpectation (μ₂ x) = χ x • (F x).timelike) ∧
      (∀ x, μ₁ x ≠ μ₂ x) := by
  intro P₁ P₂ μ₁ μ₂
  have hr₂0 : 0 < r₂ := hr₁0.trans hr₁2
  have hr₁1 : r₁ < 1 := hr₁2.trans hr₂1
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hμ ↦ ?_⟩
  · rw [fiberStateDensity_densityToFiberMeasure F hg
      (annularStateDensity_nonneg hr₁0 (hχ x).le) (annularStateDensity_measurable r₁ (χ x)),
      gravitationalStateDensity_annularStateDensity r₁ χ hr₁0 hr₁1 x]
  · rw [fiberStateDensity_densityToFiberMeasure F hg
      (annularStateDensity_nonneg hr₂0 (hχ x).le) (annularStateDensity_measurable r₂ (χ x)),
      gravitationalStateDensity_annularStateDensity r₂ χ hr₂0 hr₂1 x]
  · exact lightConeExpectation_annularStateDensity (F x) hg hr₁0 hr₁1 (hχ x).le
  · exact lightConeExpectation_annularStateDensity (F x) hg hr₂0 hr₂1 (hχ x).le
  · let S : Set RadialSphere := {q : RadialSphere | q.1.1 ∈ Set.Ioc (1 - r₂) (1 - r₁)}
    let e := (F x).tetradHomeomorph hg
    let f : PastLightConeFiber τ x → ℝ := (e '' S).indicator (fun _ ↦ 1)
    have hf_eq (q : RadialSphere) : f (e q) = S.indicator (fun _ ↦ (1 : ℝ)) q := by
      dsimp only [f]
      by_cases hq : q ∈ S
      · have hmem : e q ∈ e '' S := ⟨q, hq, rfl⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hq]
      · have hnmem : e q ∉ e '' S := fun ⟨q', hq', hqq'⟩ ↦ hq (e.injective hqq' ▸ hq')
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hq]
    have hμ_int := congrArg (fun m : Measure (PastLightConeFiber τ x) ↦ ∫ v, f v ∂m) hμ
    dsimp only [μ₁, μ₂] at hμ_int
    rw [integral_densityToFiberMeasure (F x) hg (annularStateDensity_nonneg hr₁0 (hχ x).le)
        (annularStateDensity_measurable r₁ (χ x)),
      integral_densityToFiberMeasure (F x) hg (annularStateDensity_nonneg hr₂0 (hχ x).le)
        (annularStateDensity_measurable r₂ (χ x))] at hμ_int
    have hlhs : ∫ q : RadialSphere,
        P₁ x q • f (e q) ∂tetradProductMeasure 3 = 0 := by
      have hzero : ∀ q : RadialSphere, P₁ x q • f (e q) = 0 := fun q ↦ by
        rw [hf_eq, smul_eq_mul]
        by_cases hq : q ∈ S
        · rw [Set.indicator_of_mem hq, mul_one]
          dsimp only [P₁, annularStateDensity]
          have hnmem : q.1.1 ∉ Set.Ioc (1 - r₁) (1 + r₁) := fun hmem ↦ by
            have h1 : q.1.1 ≤ 1 - r₁ := hq.2
            have h2 : 1 - r₁ < q.1.1 := hmem.1
            linarith
          exact Set.indicator_of_notMem hnmem (fun _ ↦ χ x / (8 * Real.pi * r₁))
        · rw [Set.indicator_of_notMem hq, mul_zero]
      simp only [hzero, integral_zero]
    have hrhs_pos : 0 < ∫ q : RadialSphere, P₂ x q • f (e q) ∂tetradProductMeasure 3 := by
      have hprod_eq : (fun q : RadialSphere ↦ P₂ x q • f (e q)) =
          fun q ↦ (Set.Ioc (1 - r₂) (1 - r₁)).indicator (fun _ ↦ χ x / (8 * Real.pi * r₂))
            q.1.1 := by
        ext q; rw [hf_eq, smul_eq_mul]
        by_cases hq : q ∈ S
        · have hmem : q.1.1 ∈ Set.Ioc (1 - r₂) (1 + r₂) := ⟨hq.1, hq.2.trans (by linarith)⟩
          have hmem' : q.1.1 ∈ Set.Ioc (1 - r₂) (1 - r₁) := hq
          dsimp only [P₂, annularStateDensity]
          rw [Set.indicator_of_mem hq, mul_one, Set.indicator_of_mem hmem,
            Set.indicator_of_mem hmem']
        · have hnmem' : q.1.1 ∉ Set.Ioc (1 - r₂) (1 - r₁) := hq
          rw [Set.indicator_of_notMem hq, mul_zero, Set.indicator_of_notMem hnmem']
      have hint := (integral_radial_indicator_tetrad (c := χ x / (8 * Real.pi * r₂))
        (by linarith : 0 ≤ 1 - r₂) (by linarith : 1 - r₂ ≤ 1 - r₁)).2
      rw [hprod_eq, hint]
      have hdiff : 0 < 1 - r₁ - (1 - r₂) := by linarith
      have hχ_pos : 0 < χ x := hχ x
      positivity
    rw [hlhs] at hμ_int
    linarith

end StateNonUniqueness

end Papers.arxiv_2407_13317
end
