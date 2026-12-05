module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritika Singhal, N. Shravan Kumar,
   "Characterization of vector-valued $L^1$-$L^p$ multipliers for Weyl transform",
   arXiv:2410.09462, https://arxiv.org/abs/2410.09462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.Plancherel
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.PontryaginDuality
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.PlancherelLCA
public import PaperLib.MeasureTheory.Integral.LocallyCompactRiesz
public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Papers.arxiv_2410_09462.VectorMeasuresBase
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Classical $L^1$ Fourier Multipliers (Theorem 1.1)

Formalizes the classical $L^1(G)$ Fourier multiplier characterization (**Theorem 1.1**, `FMT`,
`CWM.tex:69-77`) for Singhal and Shravan Kumar, *Characterization of vector-valued $L^1$-$L^p$
multipliers for Weyl transform* (`arXiv:2410.09462`).

## Main declarations

* `Papers.arxiv_2410_09462.groupTranslateLp`, `Papers.arxiv_2410_09462.groupConvLp`,
  `Papers.arxiv_2410_09462.fourierTransformL1`,
  `Papers.arxiv_2410_09462.fourierTransformMeasure`,
  `Papers.arxiv_2410_09462.groupConvMeasureLp`: classical LCA group translation, convolution,
  Fourier transform, Fourier–Stieltjes transform, and measure-function convolution.
* `Papers.arxiv_2410_09462.theorem_1_1_FMT`: **Theorem 1.1 (`FMT`)**, full 5-way equivalence for
  $L^1(G)$ Fourier multipliers.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise VectorMeasure ZeroAtInfty

namespace Papers.arxiv_2410_09462

/-! ### Section 1: Weak-* Compactness Helper -/

section WeakStarHelper

/-- Banach–Alaoglu cluster-point extraction in `StrongDual ℂ E`. -/
private lemma exists_weakStar_clusterPt_scalar {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {l : Filter ι} [l.NeBot] (Λ : ι → StrongDual ℂ E) {C : ℝ}
    (hbd : ∀ᶠ i in l, ‖Λ i‖ ≤ C) :
    ∃ Λ₀ : StrongDual ℂ E,
      ∀ (x : E) (z : ℂ), Tendsto (fun i ↦ Λ i x) l (𝓝 z) → Λ₀ x = z := by
  have hK_comp : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) C) :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) C
  let F : Filter (WeakDual ℂ E) := Filter.map (fun i ↦ (Λ i).toWeakDual) l
  have hF_neBot : F.NeBot := Filter.map_neBot
  have hK_mem : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) C ∈ F := by
    rw [Filter.mem_map]
    filter_upwards [hbd] with i hi
    simpa [Metric.mem_closedBall, dist_zero_right] using hi
  obtain ⟨w₀, _, hw₀⟩ := hK_comp.exists_clusterPt (Filter.le_principal_iff.mpr hK_mem)
  refine ⟨w₀.toStrongDual, fun x z hten ↦ ?_⟩
  have hev_cont : Continuous (fun w : WeakDual ℂ E ↦ w x) := WeakBilin.eval_continuous _ x
  have hcl : ClusterPt (w₀ x) (Filter.map (fun i ↦ Λ i x) l) := by
    have hmap := hw₀.map hev_cont.continuousAt tendsto_map
    simpa only [F, Filter.map_map, Function.comp_def, StrongDual.toWeakDual_apply] using hmap
  exact eq_of_nhds_neBot (hcl.mono hten)

end WeakStarHelper

/-! ### Section 2: Classical $L^1(G)$ Fourier Multiplier Theorem (Theorem 1.1, `FMT`) -/

section Theorem11

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Ordinary translation operator $(\tau_x f)(y) = f(y x^{-1})$ on $L^1(G, \mu_G)$. -/
def groupTranslateLp (μG : Measure G) [μG.IsHaarMeasure] (x : G) :
    Lp ℂ 1 μG ≃ₗᵢ[ℂ] Lp ℂ 1 μG :=
  Lp.leftTranslation μG 1 ℂ x

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Definitional unfolding of `groupTranslateLp`. -/
lemma groupTranslateLp_def (μG : Measure G) [μG.IsHaarMeasure] (x : G) :
    groupTranslateLp μG x = Lp.leftTranslation μG 1 ℂ x := by rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Almost-everywhere evaluation of `groupTranslateLp`: `(τ_x f)(y) = f(y * x⁻¹)`. -/
theorem coeFn_groupTranslateLp (μG : Measure G) [μG.IsHaarMeasure] (x : G) (f : Lp ℂ 1 μG) :
    (groupTranslateLp μG x f : G → ℂ) =ᵐ[μG] fun y ↦ f (y * x⁻¹) := by
  filter_upwards [Lp.coeFn_leftTranslation (μ := μG) (p := 1) (𝕜 := ℂ) x f] with y hy
  rw [groupTranslateLp_def, hy, mul_comm]

/-- Ordinary $L^1(G)$ convolution $(f * g)(y) = \int_G f(y x^{-1})\,g(x)\,d\mu_G(x)$. -/
def groupConvLp (μG : Measure G) [μG.IsHaarMeasure] (f g : Lp ℂ 1 μG) : Lp ℂ 1 μG :=
  Lp.convolutionL μG 1 ENNReal.one_ne_top g f

/-- Definitional unfolding of `groupConvLp`. -/
lemma groupConvLp_def (μG : Measure G) [μG.IsHaarMeasure] (f g : Lp ℂ 1 μG) :
    groupConvLp μG f g = Lp.convolutionL μG 1 ENNReal.one_ne_top g f := by rfl

/-- Bochner-integral representation of `groupConvLp`. -/
theorem groupConvLp_eq_integral (μG : Measure G) [μG.IsHaarMeasure] (f g : Lp ℂ 1 μG) :
    groupConvLp μG f g = ∫ x, g x • groupTranslateLp μG x f ∂μG :=
  Lp.convolutionL_apply g f

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] in
/-- Classical $L^1(G)$ Fourier transform $\widehat{f}(\chi) = \int_G f(x)\,\chi(x)^{-1}\,d\mu_G(x)$
(`CWM.tex:73`). -/
def fourierTransformL1 (μG : Measure G) (f : Lp ℂ 1 μG) (χ : PontryaginDual G) : ℂ :=
  ∫ x, f x * (χ x : ℂ)⁻¹ ∂μG

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] in
/-- Definitional unfolding of `fourierTransformL1`. -/
lemma fourierTransformL1_def (μG : Measure G) (f : Lp ℂ 1 μG) (χ : PontryaginDual G) :
    fourierTransformL1 μG f χ = ∫ x, f x * (χ x : ℂ)⁻¹ ∂μG := by rfl

omit [SecondCountableTopology G] in
private lemma fourierTransformL1_eq_fourierTransformCLM (μG : Measure G) [μG.IsHaarMeasure]
    (hreg : μG.Regular) (f : Lp ℂ 1 μG) (χ : PontryaginDual G) :
    fourierTransformL1 μG f χ = Lp.fourierTransformCLM μG f χ⁻¹ := by
  rw [Lp.fourierTransformCLM_apply, MeasureTheory.fourierTransform_apply, fourierTransformL1_def]
  congr 1

/-- Injectivity of `fourierTransformL1` on $L^1(G, \mu_G)$. -/
theorem fourierTransformL1_injective (μG : Measure G) [μG.IsHaarMeasure] :
    Function.Injective (fourierTransformL1 μG) := by
  have hreg : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  intro f g h
  apply Lp.fourierTransformCLM_injective μG
  ext χ
  have h1 := congrFun h χ⁻¹
  rw [fourierTransformL1_eq_fourierTransformCLM μG hreg,
    fourierTransformL1_eq_fourierTransformCLM μG hreg, inv_inv] at h1
  exact h1

/-- Fourier transform of a translate: $\widehat{\tau_x f}(\chi) = \chi(x)^{-1} \widehat{f}(\chi)$.
-/
theorem fourierTransformL1_groupTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (x : G) (f : Lp ℂ 1 μG) (χ : PontryaginDual G) :
    fourierTransformL1 μG (groupTranslateLp μG x f) χ =
      (χ x : ℂ)⁻¹ * fourierTransformL1 μG f χ := by
  have hreg : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  rw [fourierTransformL1_eq_fourierTransformCLM μG hreg,
    fourierTransformL1_eq_fourierTransformCLM μG hreg,
    groupTranslateLp_def, Lp.fourierTransformCLM_leftTranslation]
  simp only [PontryaginDual.inv_apply, Circle.coe_inv]

/-- Fourier transform of $L^1$ convolution:
$\widehat{f * g}(\chi) = \widehat{f}(\chi)\widehat{g}(\chi)$. -/
theorem fourierTransformL1_groupConvLp (μG : Measure G) [μG.IsHaarMeasure]
    (f g : Lp ℂ 1 μG) (χ : PontryaginDual G) :
    fourierTransformL1 μG (groupConvLp μG f g) χ =
      fourierTransformL1 μG f χ * fourierTransformL1 μG g χ := by
  have hreg : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  rw [fourierTransformL1_eq_fourierTransformCLM μG hreg,
    fourierTransformL1_eq_fourierTransformCLM μG hreg,
    fourierTransformL1_eq_fourierTransformCLM μG hreg, groupConvLp_def,
    Lp.fourierTransformCLM_convolutionL]
  change Lp.fourierTransformCLM μG g χ⁻¹ * Lp.fourierTransformCLM μG f χ⁻¹ = _
  exact mul_comm _ _

/-- Commutativity of $L^1(G)$ convolution on an LCA group $G$. -/
theorem groupConvLp_comm (μG : Measure G) [μG.IsHaarMeasure] (f g : Lp ℂ 1 μG) :
    groupConvLp μG f g = groupConvLp μG g f := by
  apply fourierTransformL1_injective μG
  ext χ
  rw [fourierTransformL1_groupConvLp, fourierTransformL1_groupConvLp, mul_comm]

omit [T2Space G] [SecondCountableTopology G] in
/-- For every character $\chi \in \widehat{G}$, there exists $f \in L^1(G)$ with
$\widehat{f}(\chi) \ne 0$. -/
theorem exists_fourierTransformL1_ne_zero (μG : Measure G) [μG.IsHaarMeasure]
    (χ : PontryaginDual G) :
    ∃ f : Lp ℂ 1 μG, fourierTransformL1 μG f χ ≠ 0 := by
  obtain ⟨φ, hφ⟩ := PontryaginDual.exists_cc_l1FourierTransform_ne_zero μG χ
  have hmem : MemLp (φ : G → ℂ) 1 μG := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  refine ⟨hmem.toLp φ, ?_⟩
  have heq : fourierTransformL1 μG (hmem.toLp φ) χ = PontryaginDual.l1FourierTransform μG φ χ := by
    rw [fourierTransformL1_def, PontryaginDual.l1FourierTransform_apply]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  rwa [heq]

/-- Fourier–Stieltjes transform $\widehat{\mu}(\chi) = \int_G \chi(x)^{-1}\,d\mu(x)$ of a
complex Borel measure $\mu \in M(G)$ (`CWM.tex:74`). -/
def fourierTransformMeasure (μ : VectorMeasure.boundedVariationSubmodule G ℂ)
    (χ : PontryaginDual G) : ℂ :=
  ∫ᵛ x, (χ x : ℂ)⁻¹ ∂[ContinuousLinearMap.mul ℝ ℂ; (μ : VectorMeasure G ℂ)]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] in
/-- Definitional unfolding of `fourierTransformMeasure`. -/
lemma fourierTransformMeasure_def (μ : VectorMeasure.boundedVariationSubmodule G ℂ)
    (χ : PontryaginDual G) :
    fourierTransformMeasure μ χ =
      ∫ᵛ x, (χ x : ℂ)⁻¹ ∂[ContinuousLinearMap.mul ℝ ℂ; (μ : VectorMeasure G ℂ)] := by rfl

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- Real-bilinear scalar action `(g, c) ↦ c • g` on `Lp ℂ 1 μG` for vector-measure integration. -/
private def smulGroupL1BilinReal (μG : Measure G) :
    Lp ℂ 1 μG →L[ℝ] ℂ →L[ℝ] Lp ℂ 1 μG :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ((ContinuousLinearMap.lsmul ℂ ℂ (E := Lp ℂ 1 μG)).flip g).restrictScalars ℝ
      map_add' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun c ↦ by
        change c • (g₁ + g₂) = c • g₁ + c • g₂; exact smul_add c g₁ g₂
      map_smul' := fun r g ↦ ContinuousLinearMap.ext fun c ↦ by
        change c • (r • g) = r • (c • g); rw [smul_comm] }
    1 (fun g ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun c ↦ ?_
      change ‖c • g‖ ≤ ‖g‖ * ‖c‖
      rw [norm_smul, mul_comm])

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
private lemma smulGroupL1BilinReal_apply (μG : Measure G)
    (g : Lp ℂ 1 μG) (c : ℂ) : smulGroupL1BilinReal μG g c = c • g := rfl

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
private lemma norm_smulGroupL1BilinReal_le (μG : Measure G) :
    ‖smulGroupL1BilinReal μG‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Convolution $f * \mu \in L^1(G)$ of $f \in L^1(G)$ with a complex Borel measure $\mu \in M(G)$
(`CWM.tex:75`): $f * \mu = \int_G \tau_x f\,d\mu(x)$. -/
def groupConvMeasureLp (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp ℂ 1 μG) (μ : VectorMeasure.boundedVariationSubmodule G ℂ) : Lp ℂ 1 μG :=
  ∫ᵛ x, groupTranslateLp μG x f ∂[smulGroupL1BilinReal μG; (μ : VectorMeasure G ℂ)]

private lemma integrable_groupTranslateLp_vm (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp ℂ 1 μG) (μ : VectorMeasure.boundedVariationSubmodule G ℂ) :
    (μ : VectorMeasure G ℂ).Integrable (fun x ↦ groupTranslateLp μG x f) := by
  have : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  have : IsFiniteMeasure (μ : VectorMeasure G ℂ).variation := inferInstance
  exact Integrable.of_bound
    (Lp.continuous_leftTranslation_apply (μ := μG) (p := 1) (𝕜 := ℂ)
      ENNReal.one_ne_top f).aestronglyMeasurable
    ‖f‖ (.of_forall fun x ↦ by rw [LinearIsometryEquiv.norm_map])

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Norm bound `‖groupConvMeasureLp μG f μ‖ ≤ ‖f‖ * ‖μ‖`. -/
theorem norm_groupConvMeasureLp_le (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp ℂ 1 μG) (μ : VectorMeasure.boundedVariationSubmodule G ℂ) :
    ‖groupConvMeasureLp μG f μ‖ ≤ ‖f‖ * ‖μ‖ := by
  have : IsFiniteMeasure (μ : VectorMeasure G ℂ).variation := inferInstance
  have h1 := VectorMeasure.norm_integral_le_of_norm_le_const (B := smulGroupL1BilinReal μG)
    (μ := (μ : VectorMeasure G ℂ))
    (.of_forall fun x ↦ show ‖groupTranslateLp μG x f‖ ≤ ‖f‖ by
      rw [LinearIsometryEquiv.norm_map])
  calc ‖groupConvMeasureLp μG f μ‖
      ≤ ‖f‖ * ‖smulGroupL1BilinReal μG‖ * (μ : VectorMeasure G ℂ).variation.real Set.univ := h1
    _ ≤ ‖f‖ * 1 * ‖μ‖ := by
        rw [VectorMeasure.boundedVariationSubmodule.norm_def]
        gcongr; exact norm_smulGroupL1BilinReal_le μG
    _ = ‖f‖ * ‖μ‖ := by ring

/-- Fourier transform of measure-function convolution:
$\widehat{f * \mu}(\chi) = \widehat{\mu}(\chi)\,\widehat{f}(\chi)$. -/
theorem fourierTransformL1_groupConvMeasureLp (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp ℂ 1 μG) (μ : VectorMeasure.boundedVariationSubmodule G ℂ) (χ : PontryaginDual G) :
    fourierTransformL1 μG (groupConvMeasureLp μG f μ) χ =
      fourierTransformMeasure μ χ * fourierTransformL1 μG f χ := by
  have hreg : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  let L : Lp ℂ 1 μG →L[ℝ] ℂ :=
    ((ZeroAtInftyContinuousMap.evalCLM (𝕜 := ℂ) χ⁻¹).comp
      (Lp.fourierTransformCLM μG)).restrictScalars ℝ
  have hL : ∀ g : Lp ℂ 1 μG, L g = fourierTransformL1 μG g χ := fun g ↦ by
    dsimp only [L]
    rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
      ZeroAtInftyContinuousMap.evalCLM_apply]
    exact (fourierTransformL1_eq_fourierTransformCLM μG hreg g χ).symm
  have hcomp : ((ContinuousLinearMap.compL ℝ ℂ (Lp ℂ 1 μG) ℂ L).comp
      (smulGroupL1BilinReal μG)) = (ContinuousLinearMap.mul ℝ ℂ).comp L := by
    refine ContinuousLinearMap.ext fun g ↦ ContinuousLinearMap.ext fun c ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      smulGroupL1BilinReal_apply]
    change L (c • g) = L g * c
    have hsm : L (c • g) = c * L g := by
      simp only [L, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
        ZeroAtInftyContinuousMap.evalCLM_apply, map_smul, smul_eq_mul]
    rw [hsm, mul_comm]
  rw [← hL (groupConvMeasureLp μG f μ), groupConvMeasureLp,
    VectorMeasure.continuousLinearMap_apply_integral (integrable_groupTranslateLp_vm μG f μ),
    hcomp, ← VectorMeasure.integral_continuousLinearMap_comp
      (integrable_groupTranslateLp_vm μG f μ)]
  have hfun : (fun x ↦ L (groupTranslateLp μG x f)) =
      fun x ↦ fourierTransformL1 μG f χ * (χ x : ℂ)⁻¹ := by
    ext x; rw [hL, fourierTransformL1_groupTranslateLp, mul_comm]
  rw [hfun, fourierTransformMeasure_def]
  have hint_char : (μ : VectorMeasure G ℂ).Integrable (fun x : G ↦ (χ x : ℂ)⁻¹) := by
    have : IsFiniteMeasure (μ : VectorMeasure G ℂ).variation := inferInstance
    exact Integrable.of_bound
      ((continuous_subtype_val.comp (map_continuous χ)).inv₀
        (fun x ↦ Circle.coe_ne_zero _)).aestronglyMeasurable
      1 (.of_forall fun x ↦ by rw [norm_inv, Circle.norm_coe, inv_one])
  have hmul : ContinuousLinearMap.mul ℝ ℂ = restrictBilinReal (ContinuousLinearMap.mul ℂ ℂ) := by
    ext a b; simp [restrictBilinReal_apply]
  rw [hmul, show (fun x : G ↦ fourierTransformL1 μG f χ * (χ x : ℂ)⁻¹) =
      fun x ↦ fourierTransformL1 μG f χ • (χ x : ℂ)⁻¹ from rfl,
    integral_smul_complex (ContinuousLinearMap.mul ℂ ℂ) (μ : VectorMeasure G ℂ) _ hint_char,
    smul_eq_mul, mul_comm]

/-- Norm-1 approximate identity on $L^1(G, \mu_G)$ indexed by open neighborhoods of `1 : G`. -/
private def groupApproxId (μG : Measure G) [μG.IsHaarMeasure]
    (U : TopologicalSpace.OpenNhdsOf (1 : G)) : Lp ℂ 1 μG :=
  let hK := exists_compact_subset U.isOpen U.mem
  let K' := Classical.choose hK
  have hK' : IsCompact K' ∧ (1 : G) ∈ interior K' ∧ K' ⊆ (U : Set G) := Classical.choose_spec hK
  ((μG K').toReal⁻¹ : ℂ) •
    indicatorConstLp 1 hK'.1.isClosed.measurableSet hK'.1.measure_lt_top.ne (1 : ℂ)

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
private lemma groupApproxId_properties (μG : Measure G) [μG.IsHaarMeasure]
    (U : TopologicalSpace.OpenNhdsOf (1 : G)) :
    ‖groupApproxId μG U‖ = 1 ∧
      (∫ x, groupApproxId μG U x ∂μG = 1) ∧
      (∀ᵐ x ∂μG, x ∉ (U : Set G) → groupApproxId μG U x = 0) := by
  unfold groupApproxId
  set hK := exists_compact_subset U.isOpen U.mem
  set K' := Classical.choose hK
  have hK_spec : IsCompact K' ∧ (1 : G) ∈ interior K' ∧ K' ⊆ (U : Set G) := Classical.choose_spec hK
  have hμ_pos : 0 < μG K' :=
    (isOpen_interior.measure_pos μG ⟨1, hK_spec.2.1⟩).trans_le (measure_mono interior_subset)
  have hμ_lt : μG K' < ∞ := hK_spec.1.measure_lt_top
  have hr_pos : 0 < (μG K').toReal := ENNReal.toReal_pos hμ_pos.ne' hμ_lt.ne
  have hφ_ae : ((((μG K').toReal⁻¹ : ℂ) •
      indicatorConstLp 1 hK_spec.1.isClosed.measurableSet hμ_lt.ne (1 : ℂ) : Lp ℂ 1 μG) : G → ℂ)
      =ᵐ[μG] fun x ↦ ((μG K').toReal⁻¹ : ℂ) * K'.indicator (fun _ ↦ (1 : ℂ)) x := by
    filter_upwards [Lp.coeFn_smul ((μG K').toReal⁻¹ : ℂ)
        (indicatorConstLp 1 hK_spec.1.isClosed.measurableSet hμ_lt.ne (1 : ℂ)),
      indicatorConstLp_coeFn (p := 1) (μ := μG)
        (hs := hK_spec.1.isClosed.measurableSet) (hμs := hμ_lt.ne) (c := (1 : ℂ))] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul,
      ENNReal.toReal_one, div_one, Real.rpow_one, Measure.real, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
  · rw [integral_congr_ae hφ_ae, integral_const_mul, integral_indicator_const _
      hK_spec.1.isClosed.measurableSet, Measure.real, Complex.real_smul, mul_one]
    exact_mod_cast inv_mul_cancel₀ hr_pos.ne'
  · filter_upwards [hφ_ae] with x hx hxU
    rw [hx, Set.indicator_of_notMem (fun h ↦ hxU (hK_spec.2.2 h)), mul_zero]

private lemma tendsto_groupApproxId (μG : Measure G) [μG.IsHaarMeasure] (f : Lp ℂ 1 μG) :
    Tendsto (fun U : TopologicalSpace.OpenNhdsOf (1 : G) ↦
        groupConvLp μG (groupApproxId μG U) f)
      atBot (𝓝 f) := by
  have : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  simp_rw [groupConvLp_comm μG _ f, groupConvLp_eq_integral]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : Continuous (fun x : G ↦ groupTranslateLp μG x f) :=
    Lp.continuous_leftTranslation_apply (μ := μG) (p := 1) (𝕜 := ℂ) ENNReal.one_ne_top f
  have hcont1 := hcont.continuousAt (x := 1)
  have h1 : groupTranslateLp μG 1 f = f := by rw [groupTranslateLp_def, map_one]; rfl
  rw [ContinuousAt, h1, Metric.tendsto_nhds] at hcont1
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp (hcont1 (ε / 2) (by positivity))
  refine eventually_atBot.mpr ⟨⟨⟨V, hV_open⟩, h1V⟩, fun U hU ↦ ?_⟩
  have hU_sub : (U : Set G) ⊆ V := hU
  set φ := groupApproxId μG U
  obtain ⟨hφ_norm, hint_φ, hφ_supp⟩ := groupApproxId_properties μG U
  have hdiff : (∫ x, φ x • groupTranslateLp μG x f ∂μG) - f =
      ∫ x, φ x • (groupTranslateLp μG x f - f) ∂μG := by
    have hint1 : Integrable (fun x ↦ φ x • groupTranslateLp μG x f) μG := by
      refine Integrable.mono' ((L1.integrable_coeFn φ).norm.mul_const ‖f‖)
        ((Lp.aestronglyMeasurable φ).smul hcont.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [norm_smul, LinearIsometryEquiv.norm_map]
    have hint2 : Integrable (fun x ↦ φ x • f) μG := (L1.integrable_coeFn φ).smul_const f
    have hf_eq : f = ∫ x, φ x • f ∂μG := by rw [integral_smul_const, hint_φ, one_smul]
    conv_lhs => arg 2; rw [hf_eq]
    rw [← integral_sub hint1 hint2]
    congr 1; ext x; rw [smul_sub]
  rw [dist_eq_norm, hdiff]
  calc ‖∫ x, φ x • (groupTranslateLp μG x f - f) ∂μG‖
      ≤ ∫ x, ‖φ x • (groupTranslateLp μG x f - f)‖ ∂μG := norm_integral_le_integral_norm _
    _ = ∫ x, ‖φ x‖ * ‖groupTranslateLp μG x f - f‖ ∂μG := by congr 1; ext x; exact norm_smul _ _
    _ ≤ ∫ x, ‖φ x‖ * (ε / 2) ∂μG := by
        refine integral_mono_ae ?_ ((L1.integrable_coeFn φ).norm.mul_const (ε / 2)) ?_
        · refine Integrable.mono' ((L1.integrable_coeFn φ).norm.mul_const (2 * ‖f‖))
            ((Lp.aestronglyMeasurable φ).norm.mul
              (hcont.sub continuous_const).norm.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          have h2f : ‖groupTranslateLp μG x f - f‖ ≤ 2 * ‖f‖ := by
            calc ‖groupTranslateLp μG x f - f‖ ≤ ‖groupTranslateLp μG x f‖ + ‖f‖ := norm_sub_le _ _
              _ = 2 * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]; ring
          exact mul_le_mul_of_nonneg_left h2f (norm_nonneg _)
        · filter_upwards [hφ_supp] with x hx
          by_cases hxU : x ∈ (U : Set G)
          · have hlt : ‖groupTranslateLp μG x f - f‖ < ε / 2 := by
              simpa [dist_eq_norm] using hV_sub (hU_sub hxU)
            exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
          · rw [hx hxU, norm_zero, zero_mul, zero_mul]
    _ = ‖φ‖ * (ε / 2) := by rw [integral_mul_const, L1.norm_eq_integral_norm]
    _ = ε / 2 := by rw [hφ_norm, one_mul]
    _ < ε := half_lt_self hε

/-- Uniqueness of the measure in `groupConvMeasureLp`: if `f * μ₁ = f * μ₂` for all $f \in L^1(G)$,
then `μ₁ = μ₂`. -/
theorem groupConvMeasureLp_injective (μG : Measure G) [μG.IsHaarMeasure]
    {μ₁ μ₂ : VectorMeasure.boundedVariationSubmodule G ℂ}
    (h : ∀ f : Lp ℂ 1 μG, groupConvMeasureLp μG f μ₁ = groupConvMeasureLp μG f μ₂) :
    μ₁ = μ₂ := by
  suffices hzero : ∀ ν : VectorMeasure.boundedVariationSubmodule G ℂ,
      (∀ f : Lp ℂ 1 μG, groupConvMeasureLp μG f ν = 0) → ν = 0 by
    refine sub_eq_zero.mp (hzero (μ₁ - μ₂) fun f ↦ ?_)
    change ∫ᵛ x, groupTranslateLp μG x f ∂[smulGroupL1BilinReal μG;
      (μ₁ : VectorMeasure G ℂ) - (μ₂ : VectorMeasure G ℂ)] = 0
    rw [VectorMeasure.integral_sub_vectorMeasure (integrable_groupTranslateLp_vm μG f μ₁)
      (integrable_groupTranslateLp_vm μG f μ₂)]
    exact sub_eq_zero.mpr (h f)
  intro ν hν
  apply Subtype.ext
  have : IsFiniteMeasure (ν : VectorMeasure G ℂ).variation := inferInstance
  have : (ν : VectorMeasure G ℂ).variation.Regular :=
    Measure.regular_of_locallyCompact_secondCountable _
  refine VectorMeasure.eq_zero_of_integral_eq_zero_on_compactlySupported
    (ν : VectorMeasure G ℂ) fun ψ ↦ ?_
  obtain ⟨U, hU_basis⟩ := Filter.exists_antitone_basis (𝓝 (1 : G))
  have hU_anti : Antitone U := hU_basis.antitone
  have hK_exists : ∀ n : ℕ, ∃ K : Set G, IsCompact K ∧ (1 : G) ∈ interior K ∧ K ⊆ U n := fun n ↦ by
    obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp (hU_basis.mem n)
    obtain ⟨K, hKc, h1K, hKV⟩ := exists_compact_subset hV_open h1V
    exact ⟨K, hKc, h1K, hKV.trans hV_sub⟩
  choose K hKc h1K hKU using hK_exists
  have hμK_pos : ∀ n, 0 < μG (K n) := fun n ↦
    (isOpen_interior.measure_pos μG ⟨1, h1K n⟩).trans_le (measure_mono interior_subset)
  have hμK_lt : ∀ n, μG (K n) < ∞ := fun n ↦ (hKc n).measure_lt_top
  let φn (n : ℕ) : Lp ℂ 1 μG :=
    (((μG (K n)).toReal⁻¹ : ℝ) : ℂ) •
      indicatorConstLp 1 (hKc n).isClosed.measurableSet (hμK_lt n).ne (1 : ℂ)
  have hφn_ae : ∀ n, (φn n : G → ℂ) =ᵐ[μG]
      fun r ↦ (((μG (K n)).toReal⁻¹ : ℝ) : ℂ) * (K n).indicator (fun _ ↦ (1 : ℂ)) r := fun n ↦ by
    filter_upwards [Lp.coeFn_smul (((μG (K n)).toReal⁻¹ : ℝ) : ℂ)
        (indicatorConstLp 1 (hKc n).isClosed.measurableSet (hμK_lt n).ne (1 : ℂ)),
      indicatorConstLp_coeFn (p := 1) (μ := μG)
        (hs := (hKc n).isClosed.measurableSet) (hμs := (hμK_lt n).ne) (c := (1 : ℂ))] with r h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have hφn_int : ∀ n, ∫ r, φn n r ∂μG = 1 := fun n ↦ by
    have hr := ENNReal.toReal_pos (hμK_pos n).ne' (hμK_lt n).ne
    rw [integral_congr_ae (hφn_ae n), integral_const_mul,
      integral_indicator_const _ (hKc n).isClosed.measurableSet, Measure.real,
      Complex.real_smul, mul_one]
    exact_mod_cast inv_mul_cancel₀ hr.ne'
  have hφn_norm : ∀ n, ‖φn n‖ = 1 := fun n ↦ by
    have hr := ENNReal.toReal_pos (hμK_pos n).ne' (hμK_lt n).ne
    rw [norm_smul, norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul,
      ENNReal.toReal_one, div_one, Real.rpow_one, Measure.real,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 1)).trans (hM 1)
  have hint_ψ : ∀ g : Lp ℂ 1 μG, Integrable (fun y ↦ (ψ y : ℂ) * g y) μG := fun g ↦
    ((L1.integrable_coeFn g).norm.const_mul M).mono'
      ((Complex.continuous_ofReal.comp ψ.continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g))
      (.of_forall fun y ↦ by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))
  let Λ : Lp ℂ 1 μG →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ y, (ψ y : ℂ) * g y ∂μG
        map_add' := fun g₁ g₂ ↦ by
          rw [← integral_add (hint_ψ g₁) (hint_ψ g₂)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add g₁ g₂] with y hy
          rw [hy, Pi.add_apply, mul_add]
        map_smul' := fun c g ↦ by
          simp only [RingHom.id_apply, ← integral_smul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c g] with y hy
          rw [hy, Pi.smul_apply, Complex.real_smul, Complex.real_smul]; ring }
      M (fun g ↦ by
        calc ‖∫ y, (ψ y : ℂ) * g y ∂μG‖
            ≤ ∫ y, ‖(ψ y : ℂ) * g y‖ ∂μG := norm_integral_le_integral_norm _
          _ ≤ ∫ y, M * ‖g y‖ ∂μG :=
              integral_mono (hint_ψ g).norm ((L1.integrable_coeFn g).norm.const_mul M) fun y ↦ by
                rw [norm_mul, Complex.norm_real]
                exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
          _ = M * ‖g‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm])
  have hcompΛ : ((ContinuousLinearMap.compL ℝ ℂ (Lp ℂ 1 μG) ℂ Λ).comp
      (smulGroupL1BilinReal μG)) = (ContinuousLinearMap.mul ℝ ℂ).comp Λ := by
    refine ContinuousLinearMap.ext fun g ↦ ContinuousLinearMap.ext fun c ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      smulGroupL1BilinReal_apply]
    change ∫ y, (ψ y : ℂ) * (c • g) y ∂μG = (∫ y, (ψ y : ℂ) * g y ∂μG) * c
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]; ring
  let F (n : ℕ) (x : G) : ℂ := Λ (groupTranslateLp μG x (φn n))
  have hF_int0 : ∀ n, ∫ᵛ x, F n x ∂[ContinuousLinearMap.mul ℝ ℂ; (ν : VectorMeasure G ℂ)] = 0 :=
    fun n ↦ by
      have h0 : Λ (groupConvMeasureLp μG (φn n) ν) = 0 := by rw [hν (φn n), map_zero]
      rw [← h0, groupConvMeasureLp,
        VectorMeasure.continuousLinearMap_apply_integral
          (integrable_groupTranslateLp_vm μG (φn n) ν),
        hcompΛ, ← VectorMeasure.integral_continuousLinearMap_comp
          (integrable_groupTranslateLp_vm μG (φn n) ν)]
  have hF_eq : ∀ n x, F n x = ∫ r, (ψ (r * x) : ℂ) * φn n r ∂μG := fun n x ↦ by
    change ∫ y, (ψ y : ℂ) * (groupTranslateLp μG x (φn n)) y ∂μG = _
    have h1 : (fun y ↦ (ψ y : ℂ) * (groupTranslateLp μG x (φn n)) y) =ᵐ[μG]
        fun y ↦ (ψ y : ℂ) * φn n (y * x⁻¹) := by
      filter_upwards [coeFn_groupTranslateLp μG x (φn n)] with y hy; rw [hy]
    rw [integral_congr_ae h1]
    have h2 := (measurePreserving_mul_right μG x).integral_comp
      (Homeomorph.mulRight x).toMeasurableEquiv.measurableEmbedding
      (fun y ↦ (ψ y : ℂ) * φn n (y * x⁻¹))
    rw [← h2]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    simp only [mul_inv_cancel_right]
  have hF_cont : ∀ n, Continuous (F n) := fun n ↦ by
    have : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
    exact Λ.continuous.comp
      (Lp.continuous_leftTranslation_apply (μ := μG) (p := 1) (𝕜 := ℂ) ENNReal.one_ne_top (φn n))
  have hF_bound : ∀ n x, ‖F n x‖ ≤ M := fun n x ↦
    (Λ.le_opNorm _).trans <|
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hM0 _) (norm_nonneg _)).trans_eq
        (by rw [LinearIsometryEquiv.norm_map, hφn_norm n, mul_one])
  have hF_tendsto : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (ψ x : ℂ)) := fun x ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hcont_r : Continuous (fun r : G ↦ (ψ (r * x) : ℂ)) :=
      Complex.continuous_ofReal.comp (ψ.continuous.comp (continuous_id.mul continuous_const))
    have hnhds : {r : G | ‖(ψ (r * x) : ℂ) - (ψ x : ℂ)‖ < ε / 2} ∈ 𝓝 (1 : G) := by
      filter_upwards [Metric.tendsto_nhds.mp (hcont_r.continuousAt (x := 1)).tendsto (ε / 2)
        (half_pos hε)] with r hr
      simpa [dist_eq_norm] using hr
    obtain ⟨N, hN⟩ := hU_basis.mem_iff.mp hnhds
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, hF_eq n x]
    have hint1 : Integrable (fun r ↦ (ψ (r * x) : ℂ) * φn n r) μG :=
      ((L1.integrable_coeFn (φn n)).norm.const_mul M).mono'
        (hcont_r.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (φn n)))
        (.of_forall fun r ↦ by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    have hint2 : Integrable (fun r ↦ (ψ x : ℂ) * φn n r) μG :=
      (L1.integrable_coeFn (φn n)).const_mul (ψ x : ℂ)
    have hint_sub : Integrable (fun r ↦ ((ψ (r * x) : ℂ) - (ψ x : ℂ)) * φn n r) μG :=
      (hint1.sub hint2).congr (.of_forall fun r ↦ (sub_mul _ _ _).symm)
    have hsub : (∫ r, (ψ (r * x) : ℂ) * φn n r ∂μG) - (ψ x : ℂ) =
        ∫ r, ((ψ (r * x) : ℂ) - (ψ x : ℂ)) * φn n r ∂μG := by
      have h1 : (ψ x : ℂ) = ∫ r, (ψ x : ℂ) * φn n r ∂μG := by
        rw [integral_const_mul, hφn_int n, mul_one]
      conv_lhs => rw [h1]
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (.of_forall fun r ↦ (sub_mul _ _ _).symm)
    rw [hsub]
    calc ‖∫ r, ((ψ (r * x) : ℂ) - (ψ x : ℂ)) * φn n r ∂μG‖
        ≤ ∫ r, ‖((ψ (r * x) : ℂ) - (ψ x : ℂ)) * φn n r‖ ∂μG := norm_integral_le_integral_norm _
      _ ≤ ∫ r, (ε / 2) * ‖φn n r‖ ∂μG := by
          refine integral_mono_ae hint_sub.norm
            ((L1.integrable_coeFn (φn n)).norm.const_mul (ε / 2)) ?_
          filter_upwards [hφn_ae n] with r hr
          by_cases hrK : r ∈ K n
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              (le_of_lt (hN (hU_anti hn (hKU n hrK)))) (norm_nonneg _)
          · rw [hr, Set.indicator_of_notMem hrK, mul_zero, mul_zero, norm_zero, mul_zero]
      _ = ε / 2 := by rw [integral_const_mul, ← L1.norm_eq_integral_norm, hφn_norm n, mul_one]
      _ < ε := half_lt_self hε
  have hlim : Tendsto (fun n ↦ ∫ᵛ x, F n x ∂[ContinuousLinearMap.mul ℝ ℂ; (ν : VectorMeasure G ℂ)])
      atTop (𝓝 (∫ᵛ x, (ψ x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; (ν : VectorMeasure G ℂ)])) :=
    VectorMeasure.tendsto_integral_filter_of_norm_le_const
      (.of_forall fun n ↦ (hF_cont n).aestronglyMeasurable)
      ⟨M, .of_forall fun n ↦ .of_forall (hF_bound n)⟩ (.of_forall hF_tendsto)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hF_int0 n).symm)

/-- Injectivity of the Fourier–Stieltjes transform on $M(G)$. -/
theorem fourierTransformMeasure_injective (μG : Measure G) [μG.IsHaarMeasure] :
    Function.Injective (fourierTransformMeasure (G := G)) := by
  intro μ₁ μ₂ h
  refine groupConvMeasureLp_injective μG fun f ↦ ?_
  apply fourierTransformL1_injective μG
  ext χ
  rw [fourierTransformL1_groupConvMeasureLp, fourierTransformL1_groupConvMeasureLp,
    congrFun h χ]

/-- $C_0$-pairing kernel `x ↦ ∫ y, φ (y * x) * f y ∂μG` for `φ : C₀(G, ℂ)` and compactly
supported continuous `f : C_c(G, ℂ)`. -/
private def groupC0PairingKernel (μG : Measure G) [μG.IsHaarMeasure]
    (φ : C₀(G, ℂ)) (f : C_c(G, ℂ)) : C₀(G, ℂ) where
  toFun x := ∫ y, φ (y * x) * f y ∂μG
  continuous_toFun := by
    have hf_int : Integrable (f : G → ℂ) μG := f.continuous.integrable_of_hasCompactSupport
      f.hasCompactSupport
    refine continuous_of_dominated (bound := fun y ↦ ‖φ‖ * ‖f y‖) ?_ ?_
      (hf_int.norm.const_mul ‖φ‖) ?_
    · intro x
      exact (((map_continuous φ).comp (continuous_id.mul continuous_const)).mul
        f.continuous).aestronglyMeasurable
    · intro x
      refine ae_of_all _ fun y ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm _) (norm_nonneg _)
    · refine ae_of_all _ fun y ↦ ?_
      exact ((map_continuous φ).comp (continuous_const.mul continuous_id)).mul continuous_const
  zero_at_infty' := by
    have hf_int : Integrable (f : G → ℂ) μG := f.continuous.integrable_of_hasCompactSupport
      f.hasCompactSupport
    rw [Metric.tendsto_nhds]
    intro ε hε
    let Cf : ℝ := (∫ y, ‖f y‖ ∂μG) + 1
    have hCf_pos : 0 < Cf := by
      have : 0 ≤ ∫ y, ‖f y‖ ∂μG := integral_nonneg fun _ ↦ norm_nonneg _
      linarith
    have hφ_ev : ∀ᶠ z in cocompact G, ‖φ z‖ < ε / Cf := by
      filter_upwards [Metric.tendsto_nhds.mp φ.zero_at_infty' (ε / Cf) (by positivity)] with z hz
      simpa [dist_zero_right] using hz
    rw [Filter.hasBasis_cocompact.eventually_iff] at hφ_ev
    obtain ⟨K₁, hK₁_comp, hK₁_spec⟩ := hφ_ev
    let K : Set G := (tsupport (f : G → ℂ))⁻¹ * K₁
    have hK_comp : IsCompact K := f.hasCompactSupport.inv.mul hK₁_comp
    rw [Filter.hasBasis_cocompact.eventually_iff]
    refine ⟨K, hK_comp, fun x hxK ↦ ?_⟩
    rw [dist_zero_right]
    have hint : Integrable (fun y ↦ φ (y * x) * f y) μG :=
      (hf_int.norm.const_mul ‖φ‖).mono'
        ((((map_continuous φ).comp (continuous_id.mul continuous_const)).mul
          f.continuous).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm _) (norm_nonneg _))
    calc ‖∫ y, φ (y * x) * f y ∂μG‖
        ≤ ∫ y, ‖φ (y * x) * f y‖ ∂μG := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (ε / Cf) * ‖f y‖ ∂μG := by
          refine integral_mono hint.norm (hf_int.norm.const_mul (ε / Cf)) fun y ↦ ?_
          by_cases hy : y ∈ tsupport (f : G → ℂ)
          · have hyx : y * x ∉ K₁ := by
              intro hmem
              apply hxK
              exact ⟨y⁻¹, Set.inv_mem_inv.mpr hy, y * x, hmem, by group⟩
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hK₁_spec hyx).le (norm_nonneg _)
          · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero, mul_zero]
      _ = (ε / Cf) * ∫ y, ‖f y‖ ∂μG := integral_const_mul _ _
      _ < (ε / Cf) * Cf := by gcongr; exact lt_add_one _
      _ = ε := div_mul_cancel₀ ε hCf_pos.ne'

/-- **Theorem 1.1 (`FMT`, `CWM.tex:69-77`)**: Classical $L^1(G)$ Fourier multiplier theorem
(Larsen, Theorem 0.1.1). For a continuous linear operator $T : L^1(G) \to L^1(G)$ on a locally
compact abelian group $G$, the five conditions `(i)–(v)` are equivalent. -/
theorem theorem_1_1_FMT (μG : Measure G) [μG.IsHaarMeasure]
    (T : Lp ℂ 1 μG →L[ℂ] Lp ℂ 1 μG) :
    List.TFAE
      [ ∀ x : G,
          T.comp (groupTranslateLp μG x).toLinearIsometry.toContinuousLinearMap =
            (groupTranslateLp μG x).toLinearIsometry.toContinuousLinearMap.comp T,
        ∀ f g : Lp ℂ 1 μG, T (groupConvLp μG f g) = groupConvLp μG (T f) g,
        ∃! φ : PontryaginDual G → ℂ, ∀ f : Lp ℂ 1 μG, ∀ χ : PontryaginDual G,
          fourierTransformL1 μG (T f) χ = φ χ * fourierTransformL1 μG f χ,
        ∃! μ : VectorMeasure.boundedVariationSubmodule G ℂ, ∀ f : Lp ℂ 1 μG, ∀ χ : PontryaginDual G,
          fourierTransformL1 μG (T f) χ =
            fourierTransformMeasure μ χ * fourierTransformL1 μG f χ,
        ∃! μ : VectorMeasure.boundedVariationSubmodule G ℂ, ∀ f : Lp ℂ 1 μG,
          T f = groupConvMeasureLp μG f μ ] := by
  have hregG : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  tfae_have 1 → 2 := by
    intro hi f g
    rw [groupConvLp_eq_integral, groupConvLp_eq_integral]
    have hint : Integrable (fun x ↦ g x • groupTranslateLp μG x f) μG :=
      Lp.integrable_smul_leftTranslation ENNReal.one_ne_top (L1.integrable_coeFn g) f
    rw [← T.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [map_smul]
    congr 1
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] using congrArg (fun S ↦ S f) (hi x)
  tfae_have 2 → 5 := by
    intro hii
    have : (atBot : Filter (TopologicalSpace.OpenNhdsOf (1 : G))).NeBot := inferInstance
    let l1ToC0Dual (g : Lp ℂ 1 μG) : StrongDual ℂ C₀(G, ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun φ ↦ ∫ y, φ y * g y ∂μG
          map_add' := fun φ₁ φ₂ ↦ by
            have h1 : Integrable (fun y ↦ φ₁ y * g y) μG :=
              ((L1.integrable_coeFn g).norm.const_mul ‖φ₁‖).mono'
                ((map_continuous φ₁).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
                (.of_forall fun y ↦ by
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right (φ₁.toBCF.norm_coe_le_norm y) (norm_nonneg _))
            have h2 : Integrable (fun y ↦ φ₂ y * g y) μG :=
              ((L1.integrable_coeFn g).norm.const_mul ‖φ₂‖).mono'
                ((map_continuous φ₂).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
                (.of_forall fun y ↦ by
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right (φ₂.toBCF.norm_coe_le_norm y) (norm_nonneg _))
            rw [← integral_add h1 h2]
            congr 1; ext y; exact add_mul _ _ _
          map_smul' := fun c φ ↦ by
            simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply,
              smul_eq_mul, mul_assoc, integral_const_mul] }
        ‖g‖ (fun φ ↦ by
          have hint : Integrable (fun y ↦ φ y * g y) μG :=
            ((L1.integrable_coeFn g).norm.const_mul ‖φ‖).mono'
              ((map_continuous φ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
              (.of_forall fun y ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm y) (norm_nonneg _))
          calc ‖∫ y, φ y * g y ∂μG‖
              ≤ ∫ y, ‖φ y * g y‖ ∂μG := norm_integral_le_integral_norm _
            _ ≤ ∫ y, ‖φ‖ * ‖g y‖ ∂μG :=
                integral_mono hint.norm ((L1.integrable_coeFn g).norm.const_mul ‖φ‖) fun y ↦ by
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm y) (norm_nonneg _)
            _ = ‖g‖ * ‖φ‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm, mul_comm])
    let Λ : TopologicalSpace.OpenNhdsOf (1 : G) → StrongDual ℂ C₀(G, ℂ) :=
      fun U ↦ l1ToC0Dual (T (groupApproxId μG U))
    have hΛ_bd : ∀ᶠ U in (atBot : Filter (TopologicalSpace.OpenNhdsOf (1 : G))), ‖Λ U‖ ≤ ‖T‖ :=
      .of_forall fun U ↦
        (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans <|
          (T.le_opNorm _).trans_eq (by rw [(groupApproxId_properties μG U).1, mul_one])
    obtain ⟨Λ₀, hΛ₀⟩ := exists_weakStar_clusterPt_scalar Λ hΛ_bd
    let μ_reg : VectorMeasure.regularSubmodule G ℂ := complexRieszC0Equiv.symm Λ₀
    let μ : VectorMeasure.boundedVariationSubmodule G ℂ :=
      ⟨(μ_reg : ComplexMeasure G), VectorMeasure.mem_boundedVariationSubmodule.mpr inferInstance⟩
    have hμ_dual : ComplexMeasure.toC0ComplexDualCLM (μ : ComplexMeasure G) = Λ₀ :=
      (complexRieszC0Equiv_symm_eq_iff Λ₀ μ_reg).mp rfl
    have heq_cc : ∀ f : C_c(G, ℂ),
        let hf : MemLp (f : G → ℂ) 1 μG :=
          f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
        T (hf.toLp f) = groupConvMeasureLp μG (hf.toLp f) μ := by
      intro f
      have hf : MemLp (f : G → ℂ) 1 μG :=
        f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
      set fL1 : Lp ℂ 1 μG := hf.toLp f
      have hpair_eq : ∀ φ : C₀(G, ℂ),
          ∫ y, φ y * (T fL1) y ∂μG = ∫ y, φ y * (groupConvMeasureLp μG fL1 μ) y ∂μG := by
        intro φ
        let Pφ : Lp ℂ 1 μG →L[ℂ] ℂ :=
          LinearMap.mkContinuous
            { toFun := fun g ↦ ∫ y, φ y * g y ∂μG
              map_add' := fun g₁ g₂ ↦ by
                have h1 : Integrable (fun y ↦ φ y * g₁ y) μG :=
                  ((L1.integrable_coeFn g₁).norm.const_mul ‖φ‖).mono'
                    ((map_continuous φ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g₁))
                    (.of_forall fun y ↦ by
                      rw [norm_mul]
                      exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm y) (norm_nonneg _))
                have h2 : Integrable (fun y ↦ φ y * g₂ y) μG :=
                  ((L1.integrable_coeFn g₂).norm.const_mul ‖φ‖).mono'
                    ((map_continuous φ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g₂))
                    (.of_forall fun y ↦ by
                      rw [norm_mul]
                      exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm y) (norm_nonneg _))
                rw [← integral_add h1 h2]
                refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_add g₁ g₂] with y hy
                rw [hy, Pi.add_apply, mul_add]
              map_smul' := fun c g ↦ by
                simp only [RingHom.id_apply, ← integral_smul]
                refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_smul c g] with y hy
                rw [hy, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
            ‖φ‖ (fun g ↦ by
              have hint : Integrable (fun y ↦ φ y * g y) μG :=
                ((L1.integrable_coeFn g).norm.const_mul ‖φ‖).mono'
                  ((map_continuous φ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
                  (.of_forall fun y ↦ by
                    rw [norm_mul]
                    exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm y) (norm_nonneg _))
              calc ‖∫ y, φ y * g y ∂μG‖
                  ≤ ∫ y, ‖φ y * g y‖ ∂μG := norm_integral_le_integral_norm _
                _ ≤ ∫ y, ‖φ‖ * ‖g y‖ ∂μG :=
                    integral_mono hint.norm ((L1.integrable_coeFn g).norm.const_mul ‖φ‖) fun y ↦ by
                      rw [norm_mul]
                      exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm y) (norm_nonneg _)
                _ = ‖φ‖ * ‖g‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm])
        have hPφ_tr : ∀ x : G, Pφ (groupTranslateLp μG x fL1) = groupC0PairingKernel μG φ f x :=
          fun x ↦ by
            change ∫ y, φ y * (groupTranslateLp μG x fL1) y ∂μG = ∫ r, φ (r * x) * f r ∂μG
            have h1 : (fun y ↦ φ y * (groupTranslateLp μG x fL1) y) =ᵐ[μG]
                fun y ↦ φ y * f (y * x⁻¹) := by
              filter_upwards [coeFn_groupTranslateLp μG x fL1,
                (measurePreserving_mul_right μG x⁻¹).quasiMeasurePreserving.ae hf.coeFn_toLp]
                with y hy1 hy2
              rw [hy1, hy2]
            rw [integral_congr_ae h1]
            have h2 := (measurePreserving_mul_right μG x).integral_comp
              (Homeomorph.mulRight x).toMeasurableEquiv.measurableEmbedding
              (fun y ↦ φ y * f (y * x⁻¹))
            rw [← h2]
            refine integral_congr_ae (.of_forall fun r ↦ ?_)
            simp only [mul_inv_cancel_right]
        have hRHS : ∫ y, φ y * (groupConvMeasureLp μG fL1 μ) y ∂μG =
            Λ₀ (groupC0PairingKernel μG φ f) := by
          let PR : Lp ℂ 1 μG →L[ℝ] ℂ := Pφ.restrictScalars ℝ
          change PR (groupConvMeasureLp μG fL1 μ) = _
          have hcompP : ((ContinuousLinearMap.compL ℝ ℂ (Lp ℂ 1 μG) ℂ PR).comp
              (smulGroupL1BilinReal μG)) = (ContinuousLinearMap.mul ℝ ℂ).comp PR := by
            refine ContinuousLinearMap.ext fun g ↦ ContinuousLinearMap.ext fun c ↦ ?_
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
              smulGroupL1BilinReal_apply]
            change Pφ (c • g) = Pφ g * c
            rw [map_smul, smul_eq_mul, mul_comm]
          rw [groupConvMeasureLp,
            VectorMeasure.continuousLinearMap_apply_integral (C := PR)
              (integrable_groupTranslateLp_vm μG fL1 μ),
            hcompP, ← VectorMeasure.integral_continuousLinearMap_comp (C := PR)
              (integrable_groupTranslateLp_vm μG fL1 μ)]
          rw [← hμ_dual, ComplexMeasure.toC0ComplexDualCLM_apply]
          congr 1; ext x; exact hPφ_tr x
        rw [hRHS]
        symm
        refine hΛ₀ (groupC0PairingKernel μG φ f) (Pφ (T fL1)) ?_
        have hΛ_eq : ∀ U : TopologicalSpace.OpenNhdsOf (1 : G),
            Λ U (groupC0PairingKernel μG φ f) =
              Pφ (T (groupConvLp μG (groupApproxId μG U) fL1)) := fun U ↦ by
          rw [hii, groupConvLp_comm μG (T (groupApproxId μG U)) fL1, groupConvLp_eq_integral]
          have hint := Lp.integrable_smul_leftTranslation ENNReal.one_ne_top
            (L1.integrable_coeFn (T (groupApproxId μG U))) fL1
          simp_rw [groupTranslateLp_def]
          rw [← Pφ.integral_comp_comm hint]
          simp_rw [← groupTranslateLp_def]
          change ∫ x, groupC0PairingKernel μG φ f x * (T (groupApproxId μG U)) x ∂μG = _
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [map_smul, smul_eq_mul, hPφ_tr x, mul_comm]
        simp_rw [hΛ_eq]
        exact ((Pφ.comp T).continuous.tendsto fL1).comp (tendsto_groupApproxId μG fL1)
      have hvm_eq : μG.withDensityᵥ (T fL1) = μG.withDensityᵥ (groupConvMeasureLp μG fL1 μ) := by
        have hreg1 : (μG.withDensityᵥ (T fL1)).variation.Regular :=
          Measure.regular_of_locallyCompact_secondCountable _
        have hreg2 : (μG.withDensityᵥ (groupConvMeasureLp μG fL1 μ)).variation.Regular :=
          Measure.regular_of_locallyCompact_secondCountable _
        refine ComplexMeasure.toC0ComplexDualCLM_injective (ContinuousLinearMap.ext fun φ ↦ ?_)
        rw [ComplexMeasure.toC0ComplexDualCLM_apply, ComplexMeasure.toC0ComplexDualCLM_apply]
        have hint1 : (μG.withDensityᵥ (T fL1)).Integrable (⇑φ) :=
          VectorMeasure.integrable_withDensityᵥ_of_bound (map_continuous φ).aestronglyMeasurable
            ‖φ‖ (.of_forall fun y ↦ φ.toBCF.norm_coe_le_norm y)
        have hint2 : (μG.withDensityᵥ (groupConvMeasureLp μG fL1 μ)).Integrable (⇑φ) :=
          VectorMeasure.integrable_withDensityᵥ_of_bound (map_continuous φ).aestronglyMeasurable
            ‖φ‖ (.of_forall fun y ↦ φ.toBCF.norm_coe_le_norm y)
        rw [VectorMeasure.integral_withDensityᵥ _ (L1.integrable_coeFn _) hint1,
          VectorMeasure.integral_withDensityᵥ _ (L1.integrable_coeFn _) hint2]
        exact hpair_eq φ
      apply Lp.ext
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := μG)
        (fun s _ _ ↦ (L1.integrable_coeFn _).integrableOn)
        (fun s _ _ ↦ (L1.integrable_coeFn _).integrableOn) fun s hs _ ↦ ?_
      have h1 := withDensityᵥ_apply (L1.integrable_coeFn (T fL1)) hs
      have h2 := withDensityᵥ_apply (L1.integrable_coeFn (groupConvMeasureLp μG fL1 μ)) hs
      rw [← h1, ← h2, hvm_eq]
    have hcont_conv : Continuous (fun f : Lp ℂ 1 μG ↦ groupConvMeasureLp μG f μ) := by
      rw [Metric.continuous_iff]
      intro f ε hε
      refine ⟨ε / (‖μ‖ + 1), by positivity, fun g hg ↦ ?_⟩
      rw [dist_eq_norm]
      have hsub : groupConvMeasureLp μG g μ - groupConvMeasureLp μG f μ =
          groupConvMeasureLp μG (g - f) μ := by
        rw [groupConvMeasureLp, groupConvMeasureLp, groupConvMeasureLp,
          ← VectorMeasure.integral_fun_sub (integrable_groupTranslateLp_vm μG g μ)
            (integrable_groupTranslateLp_vm μG f μ)]
        congr 1; ext x; rw [map_sub]
      rw [hsub]
      calc ‖groupConvMeasureLp μG (g - f) μ‖
          ≤ ‖g - f‖ * ‖μ‖ := norm_groupConvMeasureLp_le μG (g - f) μ
        _ ≤ ‖g - f‖ * (‖μ‖ + 1) := by gcongr; linarith
        _ < (ε / (‖μ‖ + 1)) * (‖μ‖ + 1) := by gcongr; simpa [dist_eq_norm] using hg
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hforall : ∀ f : Lp ℂ 1 μG, T f = groupConvMeasureLp μG f μ := by
      intro f
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have hM : 0 < ‖T‖ + ‖μ‖ + 1 := by positivity
      obtain ⟨g, hg_supp, hfg, hg_cont, hg_mem⟩ :=
        MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top
          (Lp.memLp f) (ENNReal.ofReal_pos.mpr (div_pos hε hM)).ne'
      let gCc : C_c(G, ℂ) := ⟨⟨g, hg_cont⟩, hg_supp⟩
      set gL1 : Lp ℂ 1 μG := hg_mem.toLp g
      have hfg_norm : ‖f - gL1‖ ≤ ε / (‖T‖ + ‖μ‖ + 1) := by
        rw [Lp.norm_def]
        have heq : eLpNorm (⇑(f - gL1)) 1 μG = eLpNorm (⇑f - g) 1 μG := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub f gL1, hg_mem.coeFn_toLp] with y h1 h2
          rw [h1, Pi.sub_apply, h2]; rfl
        rw [heq]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfg
      have heqg : T gL1 = groupConvMeasureLp μG gL1 μ := heq_cc gCc
      have hsub_conv : groupConvMeasureLp μG f μ - groupConvMeasureLp μG gL1 μ =
          groupConvMeasureLp μG (f - gL1) μ := by
        rw [groupConvMeasureLp, groupConvMeasureLp, groupConvMeasureLp,
          ← VectorMeasure.integral_fun_sub (integrable_groupTranslateLp_vm μG f μ)
            (integrable_groupTranslateLp_vm μG gL1 μ)]
        congr 1; ext x; rw [map_sub]
      rw [dist_eq_norm]
      have hsplit : T f - groupConvMeasureLp μG f μ =
          T (f - gL1) - groupConvMeasureLp μG (f - gL1) μ := by
        rw [map_sub, ← hsub_conv, heqg]; abel
      rw [hsplit]
      calc ‖T (f - gL1) - groupConvMeasureLp μG (f - gL1) μ‖
          ≤ ‖T (f - gL1)‖ + ‖groupConvMeasureLp μG (f - gL1) μ‖ := norm_sub_le _ _
        _ ≤ ‖T‖ * ‖f - gL1‖ + ‖f - gL1‖ * ‖μ‖ :=
            add_le_add (T.le_opNorm _) (norm_groupConvMeasureLp_le μG _ μ)
        _ = (‖T‖ + ‖μ‖) * ‖f - gL1‖ := by ring
        _ ≤ (‖T‖ + ‖μ‖ + 1) * (ε / (‖T‖ + ‖μ‖ + 1)) := by
            have h1 : ‖T‖ + ‖μ‖ ≤ ‖T‖ + ‖μ‖ + 1 := by linarith
            exact mul_le_mul h1 hfg_norm (norm_nonneg _) (by positivity)
        _ = ε := mul_div_cancel₀ ε hM.ne'
    exact ⟨μ, hforall, fun ν hν ↦
      groupConvMeasureLp_injective μG fun f ↦ (hν f).symm.trans (hforall f)⟩
  tfae_have 5 → 4 := by
    rintro ⟨μ, hμ, _⟩
    refine ⟨μ, fun f χ ↦ ?_, fun ν hν ↦ ?_⟩
    · rw [hμ f, fourierTransformL1_groupConvMeasureLp]
    · refine fourierTransformMeasure_injective μG (funext fun χ ↦ ?_)
      obtain ⟨f, hf⟩ := exists_fourierTransformL1_ne_zero μG χ
      have h1 := hν f χ
      rw [hμ f, fourierTransformL1_groupConvMeasureLp] at h1
      exact mul_right_cancel₀ hf h1.symm
  tfae_have 4 → 3 := by
    rintro ⟨μ, hμ, _⟩
    refine ⟨fourierTransformMeasure μ, hμ, fun φ hφ ↦ funext fun χ ↦ ?_⟩
    obtain ⟨f, hf⟩ := exists_fourierTransformL1_ne_zero μG χ
    have h1 := (hφ f χ).symm.trans (hμ f χ)
    exact mul_right_cancel₀ hf h1
  tfae_have 3 → 1 := by
    rintro ⟨φ, hφ, _⟩ x
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    apply fourierTransformL1_injective μG
    ext χ
    rw [hφ, fourierTransformL1_groupTranslateLp, fourierTransformL1_groupTranslateLp, hφ]
    ring
  tfae_finish

end Theorem11

end Papers.arxiv_2410_09462
