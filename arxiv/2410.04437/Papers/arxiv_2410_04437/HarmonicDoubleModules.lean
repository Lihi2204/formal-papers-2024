module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans G Feichtinger, "Upcoming Terminology
   in the World of Function Spaces", arXiv:2410.04437, https://arxiv.org/abs/2410.04437v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans G. Feichtinger,
"Upcoming Terminology in the World of Function Spaces", arXiv:2410.04437 (v1),
https://arxiv.org/abs/2410.04437v1.
Original paper copyright (c) 2024 Hans G. Feichtinger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2410_04437/README.md.
-/

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_2410_04437.FunctionSpaceComparison
public import Papers.arxiv_2410_04437.TemperedNorms

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Homogeneous Banach Spaces, Segal Algebras, and Double Modules

This module formalizes Sections 4 and 8 ("Function Spaces in Harmonic Analysis" and
"Double Modules") of Hans G. Feichtinger,
*"Upcoming Terminology in the World of Function Spaces"*, `arXiv:2410.04437v1`:

1. **Beurling weights and Beurling `L¹_w` embeddings (Sections 4 and 8)**: submultiplicative
   weights `w(x + y) ≤ w(x) w(y)` and Beurling weights `w(x) ≥ 1`, verifying that
   `2 * (1 + ‖x‖²)` is submultiplicative on `ℝᵈ` and that `WeightedLpOne ℂ μ w` embeds
   contractively into `Lp ℂ 1 μ` whenever `1 ≤ w`.
2. **Homogeneous Banach spaces and Segal ideals via Bochner convolution (Section 4,
   `\label{LiIdeal00}` and `\label{homBan00}`)**: solid BF-spaces on locally compact Hausdorff
   abelian groups with isometric and strongly continuous translations (`IsHomogeneousBFSpace`),
   yielding the Bochner vector-valued convolution action `convAction ι g f = ∫ g(y) • L_y f dμ`
   with `‖convAction ι g f‖ ≤ ‖g‖_{L¹} ‖f‖_E`, and Segal algebras (`IsSegalAlgebra`) embedding
   continuously into `L¹(G)`, instantiated on `Lp ℂ p μ` (`1 ≤ p < ∞`) and `Lp ℂ 1 μ`.
3. **Unitary characters, modulation operators, and Double Modules (Section 8)**: characters
   `χ_s(x) = exp(2π i ⟪s, x⟫)` on `ℝᵈ`, isometric modulation `modulateSolidCLM ι s` on every
   solid BF-space, contractive pointwise Banach module actions of `L^∞(ℝᵈ)` and `C₀(ℝᵈ)`, and
   translation- and modulation-invariant solid BF-spaces with Beurling weights, instantiated on
   `Lp ℂ p volume` (`1 ≤ p ≤ ∞`) and `WeightedLpOne ℂ volume (quadWeight d)`.

## Main declarations

* **Beurling weights**: `Papers.arxiv_2410_04437.IsSubmultiplicativeWeight`,
  `Papers.arxiv_2410_04437.IsBeurlingWeight`,
  `Papers.arxiv_2410_04437.isSubmultiplicativeWeight_two_mul_quadWeight`,
  `Papers.arxiv_2410_04437.weightedLpOneToLpOneCLM`.
* **Homogeneous Banach spaces & Segal algebras**:
  `Papers.arxiv_2410_04437.IsHomogeneousBFSpace`,
  `Papers.arxiv_2410_04437.IsHomogeneousBFSpace.continuous_translateCLM_apply`,
  `Papers.arxiv_2410_04437.integrable_smul_translateCLM`,
  `Papers.arxiv_2410_04437.convAction`, `Papers.arxiv_2410_04437.norm_convAction_le`,
  `Papers.arxiv_2410_04437.IsSegalAlgebra`, `Papers.arxiv_2410_04437.IsSegalAlgebra.toL1CLM`,
  `Papers.arxiv_2410_04437.instIsHomogeneousBFSpaceLp`,
  `Papers.arxiv_2410_04437.instIsSegalAlgebraLpOne`,
  `Papers.arxiv_2410_04437.isHomogeneousBFSpace_lp_euclideanSpace`,
  `Papers.arxiv_2410_04437.isSegalAlgebra_lpOne_euclideanSpace`.
* **Characters, modulation & Double Modules**: `Papers.arxiv_2410_04437.charFun`,
  `Papers.arxiv_2410_04437.norm_charFun`, `Papers.arxiv_2410_04437.charLpInfty`,
  `Papers.arxiv_2410_04437.modulateSolidCLM`, `Papers.arxiv_2410_04437.norm_modulateSolidCLM`,
  `Papers.arxiv_2410_04437.c0PointwiseActCLM`,
  `Papers.arxiv_2410_04437.IsTranslationModulationInvariantSpace`,
  `Papers.arxiv_2410_04437.isTranslationModulationInvariantSpace_lp`,
  `Papers.arxiv_2410_04437.isTranslationModulationInvariantSpace_weightedLpOne_quadWeight`.

## Source correspondence

* Section 4 (lines 388–413):
  `IsBeurlingWeight`, `weightedLpOneToLpOneCLM`, `IsHomogeneousBFSpace`, `convAction`,
  `norm_convAction_le`, `IsSegalAlgebra`, `IsSegalAlgebra.toL1CLM`,
  `instIsHomogeneousBFSpaceLp`, `instIsSegalAlgebraLpOne`,
  `isHomogeneousBFSpace_lp_euclideanSpace`, `isSegalAlgebra_lpOne_euclideanSpace`.
* Section 8 (lines 633–685): `charFun`, `charLpInfty`, `modulateSolidCLM`,
  `norm_modulateSolidCLM`, `c0PointwiseActCLM`, `IsTranslationModulationInvariantSpace`,
  `isTranslationModulationInvariantSpace_lp`,
  `isTranslationModulationInvariantSpace_weightedLpOne_quadWeight`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory PaperLib.MeasureTheory Measure Set Topology
open scoped ENNReal NNReal RealInnerProductSpace ZeroAtInfty

namespace Papers.arxiv_2410_04437

/-! ### 1. Submultiplicative and Beurling Weights -/

/-- A strictly positive weight `w : G → ℝ` on an additive structure `G` is
*submultiplicative* if `w(x + y) ≤ w(x) * w(y)` for all `x, y : G`. -/
def IsSubmultiplicativeWeight {G : Type*} [Add G] (w : G → ℝ) : Prop :=
  (∀ x : G, 0 < w x) ∧ ∀ x y : G, w (x + y) ≤ w x * w y

/-- A *Beurling weight* `w : G → ℝ` on an additive structure `G` is a submultiplicative weight
bounded below by `1` (`1 ≤ w x`). -/
def IsBeurlingWeight {G : Type*} [Add G] (w : G → ℝ) : Prop :=
  (∀ x : G, 1 ≤ w x) ∧ ∀ x y : G, w (x + y) ≤ w x * w y

theorem IsBeurlingWeight.toIsSubmultiplicativeWeight {G : Type*} [Add G] {w : G → ℝ}
    (hw : IsBeurlingWeight w) : IsSubmultiplicativeWeight w :=
  ⟨fun x ↦ zero_lt_one.trans_le (hw.1 x), hw.2⟩

/-- The constant weight `1` is a Beurling weight on any additive structure. -/
theorem isBeurlingWeight_one (G : Type*) [Add G] :
    IsBeurlingWeight (fun _ : G ↦ (1 : ℝ)) :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ by norm_num⟩

/-- On `EuclideanSpace ℝ (Fin d)`, `w(x) = 2 * (1 + ‖x‖ ^ 2)` is a submultiplicative weight. -/
theorem isSubmultiplicativeWeight_two_mul_quadWeight (d : ℕ) :
    IsSubmultiplicativeWeight (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * quadWeight d x) := by
  refine ⟨fun x ↦ mul_pos zero_lt_two (quadWeight_pos d x), fun x y ↦ ?_⟩
  dsimp only
  rw [quadWeight_apply, quadWeight_apply, quadWeight_apply]
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ * ‖y‖)]

/-- For any measurable Beurling weight `w` (`1 ≤ w x`), `WeightedLpOne ℂ μ w` embeds contractive-
linearly into `Lp ℂ 1 μ` (`‖weightedLpOneToLpOneCLM hw_meas hw f‖ ≤ ‖f‖`). -/
def weightedLpOneToLpOneCLM {α : Type*} [MeasurableSpace α] [Add α] {μ : Measure α} {w : α → ℝ}
    (hw_meas : Measurable w) (hw : IsBeurlingWeight w) :
    WeightedLpOne ℂ μ w →L[ℂ] Lp ℂ 1 μ :=
  let hw_pos : ∀ x, 0 < w x := fun x ↦ zero_lt_one.trans_le (hw.1 x)
  let ι₀ := weightedLpOneToAEEqFunLM ℂ μ hw_meas hw_pos
  have hint_f : ∀ f : WeightedLpOne ℂ μ w, Integrable (fun x ↦ (ι₀ f) x) μ := fun f ↦ by
    have hmul := WeightedLpOne.integrable_norm_mul hw_meas hw_pos f
    refine hmul.mono' (AEEqFun.aestronglyMeasurable (ι₀ f)) (Eventually.of_forall fun x ↦ ?_)
    exact le_mul_of_one_le_right (norm_nonneg _) (hw.1 x)
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_one_iff_integrable.mpr (hint_f f)).toLp (fun x ↦ (ι₀ f) x)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_one_iff_integrable.mpr (hint_f (f + g))).coeFn_toLp,
          Lp.coeFn_add ((memLp_one_iff_integrable.mpr (hint_f f)).toLp _)
            ((memLp_one_iff_integrable.mpr (hint_f g)).toLp _),
          (memLp_one_iff_integrable.mpr (hint_f f)).coeFn_toLp,
          (memLp_one_iff_integrable.mpr (hint_f g)).coeFn_toLp,
          AEEqFun.coeFn_add (ι₀ f) (ι₀ g)] with x hfg hadd hf hg hι
        have hι_add : (ι₀ (f + g) : α → ℂ) x = (ι₀ f : α → ℂ) x + (ι₀ g : α → ℂ) x := by
          rw [map_add]; exact hι
        rw [hfg, hadd, Pi.add_apply, hf, hg, hι_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_one_iff_integrable.mpr (hint_f (c • f))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_one_iff_integrable.mpr (hint_f f)).toLp _),
          (memLp_one_iff_integrable.mpr (hint_f f)).coeFn_toLp,
          AEEqFun.coeFn_smul c (ι₀ f)] with x hcf hsmul hf hι
        have hι_smul : (ι₀ (c • f) : α → ℂ) x = c • (ι₀ f : α → ℂ) x := by
          rw [map_smul]; exact hι
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, hι_smul] }
    1
    fun f ↦ by
      change ‖(memLp_one_iff_integrable.mpr (hint_f f)).toLp (fun x ↦ (ι₀ f) x)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm,
        ← integral_norm_eq_lintegral_eNorm (AEEqFun.aestronglyMeasurable (ι₀ f)),
        WeightedLpOne.norm_eq_integral hw_meas hw_pos f]
      · exact integral_mono (hint_f f).norm (WeightedLpOne.integrable_norm_mul hw_meas hw_pos f)
          fun x ↦ le_mul_of_one_le_right (norm_nonneg _) (hw.1 x)
      · exact AEEqFun.aestronglyMeasurable (ι₀ f)

/-- Norm contraction `‖weightedLpOneToLpOneCLM hw_meas hw f‖ ≤ ‖f‖`. -/
theorem norm_weightedLpOneToLpOneCLM_apply_le {α : Type*} [MeasurableSpace α] [Add α]
    {μ : Measure α} {w : α → ℝ} (hw_meas : Measurable w) (hw : IsBeurlingWeight w)
    (f : WeightedLpOne ℂ μ w) :
    ‖weightedLpOneToLpOneCLM (μ := μ) hw_meas hw f‖ ≤ ‖f‖ := by
  have hop : ‖weightedLpOneToLpOneCLM (μ := μ) hw_meas hw‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
    let hw_pos : ∀ x, 0 < w x := fun x ↦ zero_lt_one.trans_le (hw.1 x)
    let ι₀ := weightedLpOneToAEEqFunLM ℂ μ hw_meas hw_pos
    have hint_g : Integrable (fun x ↦ (ι₀ g) x) μ :=
      (WeightedLpOne.integrable_norm_mul hw_meas hw_pos g).mono'
        (AEEqFun.aestronglyMeasurable (ι₀ g))
        (Eventually.of_forall fun x ↦ le_mul_of_one_le_right (norm_nonneg _) (hw.1 x))
    rw [weightedLpOneToLpOneCLM, LinearMap.mkContinuous_apply]
    change ‖(memLp_one_iff_integrable.mpr hint_g).toLp (fun x ↦ (ι₀ g) x)‖ ≤ 1 * ‖g‖
    rw [one_mul, Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm,
      ← integral_norm_eq_lintegral_eNorm (AEEqFun.aestronglyMeasurable (ι₀ g)),
      WeightedLpOne.norm_eq_integral hw_meas hw_pos g]
    · exact integral_mono hint_g.norm (WeightedLpOne.integrable_norm_mul hw_meas hw_pos g)
        fun x ↦ le_mul_of_one_le_right (norm_nonneg _) (hw.1 x)
    · exact AEEqFun.aestronglyMeasurable (ι₀ g)
  exact ((weightedLpOneToLpOneCLM (μ := μ) hw_meas hw).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) hop)

/-! ### 2. Homogeneous Banach Spaces, Bochner Convolution Action, and Segal Algebras -/

/-- A *homogeneous Banach space* (Katznelson) over a locally compact Hausdorff abelian group `G`
with Haar measure `μ`: a solid BF-space `(E, ι)` over `ℂ` whose translation operators
`translateCLM ι y` are isometric and strongly continuous at `0`. -/
class IsHomogeneousBFSpace (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (ι : E →ₗ[ℂ] (G →ₘ[μ] ℂ)) : Prop
    extends IsTranslationInvariantSolidBFSpace ℂ μ ι where
  /-- Translations act isometrically on `E`. -/
  norm_translateCLM (y : G) (f : E) : ‖translateCLM ι y f‖ = ‖f‖
  /-- Translations are strongly continuous at `0 : G`. -/
  tendsto_translateCLM (f : E) : Tendsto (fun y : G ↦ translateCLM ι y f) (𝓝 0) (𝓝 f)

/-- A *Segal algebra* (Reiter) over `(G, μ)`: a homogeneous Banach space `(E, ι)` continuously
embedded into `Lp ℂ 1 μ`. -/
class IsSegalAlgebra (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (ι : E →ₗ[ℂ] (G →ₘ[μ] ℂ)) : Prop
    extends IsHomogeneousBFSpace G μ ι where
  /-- Continuous embedding of `E` into `L¹(G, μ)`. -/
  exists_l1_bound :
    ∃ C > 0, ∀ f : E, MemLp (ι f) 1 μ ∧ eLpNorm (ι f) 1 μ ≤ ENNReal.ofReal (C * ‖f‖)

section HomogeneousBFSpaceAPI

variable {G E : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Strong continuity of `y ↦ translateCLM ι y f` at every `y₀ : G` via the group action law
`L_{y₀ + h} f - L_{y₀} f = L_{y₀} (L_h f - f)`. -/
theorem IsHomogeneousBFSpace.continuous_translateCLM_apply (ι : E →ₗ[ℂ] (G →ₘ[μ] ℂ))
    [IsHomogeneousBFSpace G μ ι] (f : E) :
    Continuous (fun y : G ↦ translateCLM ι y f) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hshift : Tendsto (fun y : G ↦ y - y₀) (𝓝 y₀) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_right y₀).tendsto y₀
  have hcomp : Tendsto (fun y : G ↦ ‖translateCLM ι (y - y₀) f - f‖) (𝓝 y₀) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp
      (IsHomogeneousBFSpace.tendsto_translateCLM (ι := ι) f)).comp hshift
  refine hcomp.congr fun y ↦ ?_
  have hdiff : translateCLM ι y f - translateCLM ι y₀ f =
      translateCLM ι y₀ (translateCLM ι (y - y₀) f - f) := by
    rw [map_sub, ← ContinuousLinearMap.comp_apply, ← translateCLM_add, add_sub_cancel]
  rw [hdiff, IsHomogeneousBFSpace.norm_translateCLM]

/-- Vector-valued Bochner convolution action `(g, f) ↦ ∫ y, (g y) • translateCLM ι y f ∂μ` of
`Lp ℂ 1 μ` on a homogeneous Banach space `(E, ι)` (Section 4, line 402). -/
def convAction (ι : E →ₗ[ℂ] (G →ₘ[μ] ℂ)) [IsHomogeneousBFSpace G μ ι]
    (g : Lp ℂ 1 μ) (f : E) : E :=
  ∫ y : G, (g y) • translateCLM ι y f ∂μ

theorem convAction_def (ι : E →ₗ[ℂ] (G →ₘ[μ] ℂ)) [IsHomogeneousBFSpace G μ ι]
    (g : Lp ℂ 1 μ) (f : E) :
    convAction ι g f = ∫ y : G, (g y) • translateCLM ι y f ∂μ := rfl

/-- Fundamental Banach module / Segal ideal norm estimate:
`‖convAction ι g f‖ ≤ ‖g‖ * ‖f‖` for all `g ∈ Lp ℂ 1 μ` and `f ∈ E`. -/
theorem norm_convAction_le (ι : E →ₗ[ℂ] (G →ₘ[μ] ℂ)) [IsHomogeneousBFSpace G μ ι]
    (g : Lp ℂ 1 μ) (f : E) :
    ‖convAction ι g f‖ ≤ ‖g‖ * ‖f‖ := by
  calc ‖convAction ι g f‖
      ≤ ∫ y : G, ‖(g y) • translateCLM ι y f‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ y : G, ‖g y‖ * ‖f‖ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [norm_smul, IsHomogeneousBFSpace.norm_translateCLM])
    _ = (∫ y : G, ‖g y‖ ∂μ) * ‖f‖ := integral_mul_const _ _
    _ = ‖g‖ * ‖f‖ := by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm,
          ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
        exact Lp.aestronglyMeasurable g

section ConvolutionModule

variable [SecondCountableTopology G]

/-- Bochner `μ`-integrability of `y ↦ (g y) • translateCLM ι y f` for `g ∈ Lp ℂ 1 μ` and `f ∈ E`
in any homogeneous Banach space `(E, ι)`. -/
theorem integrable_smul_translateCLM (ι : E →ₗ[ℂ] (G →ₘ[μ] ℂ)) [IsHomogeneousBFSpace G μ ι]
    (g : Lp ℂ 1 μ) (f : E) :
    Integrable (fun y : G ↦ (g y) • translateCLM ι y f) μ := by
  have hg_int : Integrable (fun y : G ↦ g y) μ := memLp_one_iff_integrable.mp (Lp.memLp g)
  have hmeas : AEStronglyMeasurable (fun y : G ↦ (g y) • translateCLM ι y f) μ :=
    hg_int.aestronglyMeasurable.smul
      (IsHomogeneousBFSpace.continuous_translateCLM_apply ι f).aestronglyMeasurable
  refine (hg_int.norm.mul_const ‖f‖).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, IsHomogeneousBFSpace.norm_translateCLM]

/-- Left additivity of the vector-valued convolution action. -/
theorem convAction_add_left (ι : E →ₗ[ℂ] (G →ₘ[μ] ℂ)) [IsHomogeneousBFSpace G μ ι]
    (g₁ g₂ : Lp ℂ 1 μ) (f : E) :
    convAction ι (g₁ + g₂) f = convAction ι g₁ f + convAction ι g₂ f := by
  have h1 := integrable_smul_translateCLM ι g₁ f
  have h2 := integrable_smul_translateCLM ι g₂ f
  rw [convAction_def, convAction_def, convAction_def, ← integral_add h1 h2]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add g₁ g₂] with y hy
  rw [hy, Pi.add_apply, add_smul]

/-- Right additivity of the vector-valued convolution action. -/
theorem convAction_add_right (ι : E →ₗ[ℂ] (G →ₘ[μ] ℂ)) [IsHomogeneousBFSpace G μ ι]
    (g : Lp ℂ 1 μ) (f₁ f₂ : E) :
    convAction ι g (f₁ + f₂) = convAction ι g f₁ + convAction ι g f₂ := by
  have h1 := integrable_smul_translateCLM ι g f₁
  have h2 := integrable_smul_translateCLM ι g f₂
  rw [convAction_def, convAction_def, convAction_def, ← integral_add h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [map_add, smul_add]

/-- Canonical continuous `ℂ`-linear embedding of a Segal algebra `(E, ι)` into `Lp ℂ 1 μ`. -/
def IsSegalAlgebra.toL1CLM (ι : E →ₗ[ℂ] (G →ₘ[μ] ℂ)) [IsSegalAlgebra G μ ι] :
    E →L[ℂ] Lp ℂ 1 μ :=
  let h := IsSegalAlgebra.exists_l1_bound (G := G) (μ := μ) (ι := ι)
  LinearMap.mkContinuous
    { toFun := fun f ↦ (h.choose_spec.2 f).1.toLp (fun x ↦ (ι f) x)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(h.choose_spec.2 (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((h.choose_spec.2 f).1.toLp _) ((h.choose_spec.2 g).1.toLp _),
          (h.choose_spec.2 f).1.coeFn_toLp, (h.choose_spec.2 g).1.coeFn_toLp,
          AEEqFun.coeFn_add (ι f) (ι g)] with x hfg hadd hf hg hι
        have hι_add : (ι (f + g) : G → ℂ) x = (ι f : G → ℂ) x + (ι g : G → ℂ) x := by
          rw [map_add]; exact hι
        rw [hfg, hadd, Pi.add_apply, hf, hg, hι_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(h.choose_spec.2 (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((h.choose_spec.2 f).1.toLp _),
          (h.choose_spec.2 f).1.coeFn_toLp, AEEqFun.coeFn_smul c (ι f)] with x hcf hsmul hf hι
        have hι_smul : (ι (c • f) : G → ℂ) x = c • (ι f : G → ℂ) x := by
          rw [map_smul]; exact hι
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, hι_smul] }
    h.choose
    fun f ↦ by
      change ‖(h.choose_spec.2 f).1.toLp (fun x ↦ (ι f) x)‖ ≤ h.choose * ‖f‖
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg h.choose_spec.1.le (norm_nonneg f)) (h.choose_spec.2 f).2

end ConvolutionModule

end HomogeneousBFSpaceAPI

section HomogeneousSegalInstances

private lemma measurePreserving_sub_right_haar' {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] (y : G) :
    MeasurePreserving (fun x : G ↦ x - y) μ μ := by
  have heq : (fun x : G ↦ x - y) = fun x : G ↦ -y + x := funext fun _ ↦ by
    rw [sub_eq_add_neg, add_comm]
  rw [heq]; exact measurePreserving_add_left μ (-y)

private lemma translateCLM_lp_eq_compMeasurePreserving {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : G) (f : Lp ℂ p μ) :
    translateCLM (lpToAEEqFunLM ℂ μ p) y f =
      Lp.compMeasurePreserving (fun x : G ↦ x - y) (measurePreserving_sub_right_haar' μ y) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateCLM (lpToAEEqFunLM ℂ μ p) y f,
    Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right_haar' μ y)] with x hx₁ hx₂
  rw [coeFn_lpToAEEqFunLM, coeFn_lpToAEEqFunLM] at hx₁
  exact hx₁.trans hx₂.symm

/-- For every `1 ≤ p < ∞` and inner-regular Haar measure `μ` on a locally compact Hausdorff
abelian group `G`, `Lp ℂ p μ` is a Katznelson homogeneous Banach space. -/
instance instIsHomogeneousBFSpaceLp {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    [μ.InnerRegularCompactLTTop] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    IsHomogeneousBFSpace G μ (lpToAEEqFunLM ℂ μ p) where
  norm_translateCLM y f := by
    rw [translateCLM_lp_eq_compMeasurePreserving, Lp.norm_compMeasurePreserving]
  tendsto_translateCLM f := by
    let gMap : G → C(G, G) :=
      ContinuousMap.curry ⟨fun q : G × G ↦ q.2 - q.1, continuous_snd.sub continuous_fst⟩
    have hg_cont : Continuous gMap := (ContinuousMap.curry _).continuous
    have hg_tend : Tendsto gMap (𝓝 (0 : G)) (𝓝 (ContinuousMap.id G)) := by
      have h0 : gMap 0 = ContinuousMap.id G := by
        ext x; simp [gMap]
      rw [← h0]; exact hg_cont.tendsto 0
    have hcomp := (tendsto_const_nhds (x := f) (f := 𝓝 (0 : G))).compMeasurePreservingLp
      hg_tend (fun y ↦ measurePreserving_sub_right_haar' μ y) (MeasurePreserving.id μ) Fact.out
    simp only [ContinuousMap.coe_id, Lp.compMeasurePreserving_id_apply] at hcomp
    refine hcomp.congr fun y ↦ ?_
    exact (translateCLM_lp_eq_compMeasurePreserving μ p y f).symm

/-- For every inner-regular Haar measure `μ` on a locally compact Hausdorff abelian group `G`,
`Lp ℂ 1 μ` is a Reiter Segal algebra. -/
instance instIsSegalAlgebraLpOne {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    [μ.InnerRegularCompactLTTop] :
    IsSegalAlgebra G μ (lpToAEEqFunLM ℂ μ 1) where
  toIsHomogeneousBFSpace :=
    have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    instIsHomogeneousBFSpaceLp 1
  exists_l1_bound := ⟨1, zero_lt_one, fun f ↦ by
    refine ⟨Lp.memLp f, ?_⟩
    rw [one_mul, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
    rfl⟩

/-- On `EuclideanSpace ℝ (Fin d)` with Lebesgue measure `volume`, `Lp ℂ p volume` (`1 ≤ p < ∞`)
is a Katznelson homogeneous Banach space. -/
theorem isHomogeneousBFSpace_lp_euclideanSpace (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsHomogeneousBFSpace (EuclideanSpace ℝ (Fin d)) volume
      (lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) p) :=
  have : Fact (p ≠ ∞) := ⟨hp⟩
  instIsHomogeneousBFSpaceLp p

/-- On `EuclideanSpace ℝ (Fin d)` with Lebesgue measure `volume`, `Lp ℂ 1 volume` is a Reiter
Segal algebra. -/
theorem isSegalAlgebra_lpOne_euclideanSpace (d : ℕ) :
    IsSegalAlgebra (EuclideanSpace ℝ (Fin d)) volume
      (lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) 1) :=
  instIsSegalAlgebraLpOne

end HomogeneousSegalInstances

/-! ### 3. Unitary Characters, Modulation, Pointwise Modules, and Double Modules -/

section DoubleModules

/-- Unitary character `χ_s(x) = exp(2π i ⟪s, x⟫)` on `EuclideanSpace ℝ (Fin d)`. -/
def charFun (d : ℕ) (s x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (inner ℝ s x : ℂ))

theorem charFun_def (d : ℕ) (s x : EuclideanSpace ℝ (Fin d)) :
    charFun d s x = Complex.exp (2 * Real.pi * Complex.I * (inner ℝ s x : ℂ)) := rfl

/-- Pointwise unit modulus `‖charFun d s x‖ = 1`. -/
@[simp, grind =]
theorem norm_charFun (d : ℕ) (s x : EuclideanSpace ℝ (Fin d)) :
    ‖charFun d s x‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (inner ℝ s x : ℂ) =
      ((2 * Real.pi * inner ℝ s x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [charFun_def, heq, Complex.norm_exp_ofReal_mul_I]

@[simp, grind =]
theorem charFun_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    charFun d 0 x = 1 := by
  simp [charFun_def]

theorem charFun_add (d : ℕ) (s t x : EuclideanSpace ℝ (Fin d)) :
    charFun d (s + t) x = charFun d s x * charFun d t x := by
  rw [charFun_def, charFun_def, charFun_def, inner_add_left, Complex.ofReal_add, mul_add,
    Complex.exp_add]

theorem continuous_charFun (d : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    Continuous (charFun d s) := by
  unfold charFun
  fun_prop

/-- `charFun d s` as an element of `Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))`. -/
def charLpInfty (d : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_top_of_bound (continuous_charFun d s).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ (norm_charFun d s x).le)).toLp (charFun d s)

theorem coeFn_charLpInfty (d : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    (charLpInfty d s : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] charFun d s :=
  MemLp.coeFn_toLp _

theorem norm_charLpInfty_le (d : ℕ) (s : EuclideanSpace ℝ (Fin d)) :
    ‖charLpInfty d s‖ ≤ 1 := by
  rw [charLpInfty, Lp.norm_toLp, eLpNorm_exponent_top]
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ by
        rw [eNorm_eq_nnNorm, ENNReal.ofReal_one, ENNReal.coe_le_one_iff]
        exact (norm_charFun d s x).le))
  · exact (continuous_charFun d s).aestronglyMeasurable

/-- Continuous `ℂ`-linear modulation operator `M_s : E →L[ℂ] E` multiplying by `charFun d s` on
any solid BF-space `(E, ι)` over `EuclideanSpace ℝ (Fin d)`. -/
def modulateSolidCLM {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (ι : E →ₗ[ℂ] (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) [IsSolidBFSpace ℂ volume ι]
    (s : EuclideanSpace ℝ (Fin d)) : E →L[ℂ] E :=
  linftyActCLM ι (charLpInfty d s)

/-- Almost-everywhere evaluation of `modulateSolidCLM ι s`. -/
theorem coeFn_modulateSolidCLM {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (ι : E →ₗ[ℂ] (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))
    [IsSolidBFSpace ℂ volume ι] (s : EuclideanSpace ℝ (Fin d)) (f : E) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      (ι (modulateSolidCLM ι s f)) x = charFun d s x * (ι f) x := by
  filter_upwards [coeFn_linftyActCLM ι (charLpInfty d s) f, coeFn_charLpInfty d s] with x hx hχ
  rw [modulateSolidCLM, hx, hχ]

/-- Strong character invariance (`‖χ_s f‖_E = ‖f‖_E`, Section 8 line 644): modulation acts
isometrically on every solid BF-space over `ℝᵈ`. -/
@[simp, grind =]
theorem norm_modulateSolidCLM {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (ι : E →ₗ[ℂ] (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))
    [IsSolidBFSpace ℂ volume ι] (s : EuclideanSpace ℝ (Fin d)) (f : E) :
    ‖modulateSolidCLM ι s f‖ = ‖f‖ := by
  refine IsSolidBFSpace.norm_eq_of_ae_norm_eq (ι := ι) ?_
  filter_upwards [coeFn_modulateSolidCLM ι s f] with x hx
  rw [hx, norm_mul, norm_charFun, one_mul]

/-- Canonical `ℂ`-linear isometric embedding of `C₀(ℝᵈ, ℂ)` into `Lp ℂ ∞ volume` as a
`ContinuousLinearMap`. -/
def c0ToLpInftyCLM (d : ℕ) :
    C₀(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ]
      Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (c0ToLpInftyLI d).toContinuousLinearMap

/-- Contractive pointwise Banach module action of `C₀(ℝᵈ, ℂ)` on any solid BF-space `(E, ι)`
(Section 8, lines 654–656). -/
def c0PointwiseActCLM {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (ι : E →ₗ[ℂ] (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))
    [IsSolidBFSpace ℂ volume ι] (φ : C₀(EuclideanSpace ℝ (Fin d), ℂ)) : E →L[ℂ] E :=
  linftyActCLM ι (c0ToLpInftyCLM d φ)

/-- Norm contraction `‖c0PointwiseActCLM ι φ f‖ ≤ ‖φ‖ * ‖f‖`. -/
theorem norm_c0PointwiseActCLM_apply_le {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    (ι : E →ₗ[ℂ] (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) [IsSolidBFSpace ℂ volume ι]
    (φ : C₀(EuclideanSpace ℝ (Fin d), ℂ)) (f : E) :
    ‖c0PointwiseActCLM ι φ f‖ ≤ ‖φ‖ * ‖f‖ := by
  have h1 := norm_linftyActCLM_apply_le ι (c0ToLpInftyCLM d φ) f
  have h2 : ‖c0ToLpInftyCLM d φ‖ = ‖φ‖ := (c0ToLpInftyLI d).norm_map φ
  rwa [h2] at h1

/-- A *translation- and modulation-invariant solid BF-space* on `EuclideanSpace ℝ (Fin d)`
controlled by submultiplicative Beurling weights `w` and `v` (Section 8, lines 666–679):
`‖translateCLM ι x f‖ ≤ w x * ‖f‖` and `‖modulateSolidCLM ι s f‖ ≤ v s * ‖f‖`. -/
structure IsTranslationModulationInvariantSpace (d : ℕ)
    (w v : EuclideanSpace ℝ (Fin d) → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (ι : E →ₗ[ℂ] (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))
    [IsTranslationInvariantSolidBFSpace ℂ volume ι] : Prop where
  /-- Submultiplicativity of the translation growth weight `w`. -/
  submul_trans : IsSubmultiplicativeWeight w
  /-- Submultiplicativity of the modulation growth weight `v`. -/
  submul_mod : IsSubmultiplicativeWeight v
  /-- Weighted translation bound `‖T_x f‖ ≤ w(x) ‖f‖`. -/
  norm_translate_le (x : EuclideanSpace ℝ (Fin d)) (f : E) :
    ‖translateCLM ι x f‖ ≤ w x * ‖f‖
  /-- Weighted modulation bound `‖χ_s f‖ ≤ v(s) ‖f‖`. -/
  norm_modulate_le (s : EuclideanSpace ℝ (Fin d)) (f : E) :
    ‖modulateSolidCLM ι s f‖ ≤ v s * ‖f‖

/-- Every Lebesgue space `Lp ℂ p volume` (`1 ≤ p ≤ ∞`) on `ℝᵈ` is a translation- and
modulation-invariant solid BF-space with unit weights `w ≡ 1` and `v ≡ 1`. -/
theorem isTranslationModulationInvariantSpace_lp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsTranslationModulationInvariantSpace d (fun _ ↦ 1) (fun _ ↦ 1)
      (lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) p) where
  submul_trans := (isBeurlingWeight_one _).toIsSubmultiplicativeWeight
  submul_mod := (isBeurlingWeight_one _).toIsSubmultiplicativeWeight
  norm_translate_le x f := by
    rw [one_mul]
    have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x) volume volume := by
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x) = fun y ↦ -x + y :=
        funext fun _ ↦ by rw [sub_eq_add_neg, add_comm]
      rw [heq]; exact measurePreserving_add_left volume (-x)
    have heq_vec :
        translateCLM (lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) p) x f =
          Lp.compMeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x) hmp f := by
      refine IsBFSpace.injective (𝕜 := ℂ)
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ι := lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) p) (AEEqFun.ext ?_)
      filter_upwards [coeFn_translateCLM
          (lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) p) x f,
        Lp.coeFn_compMeasurePreserving f hmp] with z hz₁ hz₂
      rw [lpToAEEqFunLM_apply] at hz₁ ⊢
      exact hz₁.trans hz₂.symm
    rw [heq_vec, Lp.norm_compMeasurePreserving]
  norm_modulate_le s f := by
    rw [one_mul, norm_modulateSolidCLM]

/-- The quadratically weighted space `WeightedLpOne ℂ volume (quadWeight d)` on `ℝᵈ` is a
translation- and modulation-invariant solid BF-space with submultiplicative translation weight
`w(x) = 2 * (1 + ‖x‖ ^ 2)` and unit modulation weight `v(s) = 1`. -/
theorem isTranslationModulationInvariantSpace_weightedLpOne_quadWeight (d : ℕ) :
    IsTranslationModulationInvariantSpace d (fun x ↦ 2 * quadWeight d x) (fun _ ↦ 1)
      (quadWeightedLpOneToAEEqFunLM d) where
  submul_trans := isSubmultiplicativeWeight_two_mul_quadWeight d
  submul_mod := (isBeurlingWeight_one _).toIsSubmultiplicativeWeight
  norm_translate_le x f := by
    have hmod (z : EuclideanSpace ℝ (Fin d)) :
        quadWeight d (z + x) ≤ (2 * quadWeight d x) * quadWeight d z := by
      rw [quadWeight_apply, quadWeight_apply, quadWeight_apply]
      have hsq : ‖z + x‖ ^ 2 ≤ (‖z‖ + ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z x) 2
      nlinarith [sq_nonneg (‖z‖ - ‖x‖), sq_nonneg (‖z‖ * ‖x‖)]
    have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x) volume volume := by
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x) = fun y ↦ -x + y :=
        funext fun _ ↦ by rw [sub_eq_add_neg, add_comm]
      rw [heq]; exact measurePreserving_add_left volume (-x)
    let ι₀ := weightedLpOneToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (continuous_quadWeight d).measurable (quadWeight_pos d)
    have htr := coeFn_translateCLM (quadWeightedLpOneToAEEqFunLM d) x f
    have htr' : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖(ι₀ (translateCLM (quadWeightedLpOneToAEEqFunLM d) x f)) z‖ * quadWeight d z ≤
          ‖(ι₀ f) (z - x)‖ * ((2 * quadWeight d x) * quadWeight d (z - x)) := by
      filter_upwards [htr] with z hz
      rw [quadWeightedLpOneToAEEqFunLM_apply, quadWeightedLpOneToAEEqFunLM_apply] at hz
      rw [hz]
      exact mul_le_mul_of_nonneg_left (by simpa only [sub_add_cancel] using hmod (z - x))
        (norm_nonneg _)
    have hint_lhs : Integrable
        (fun z ↦ ‖(ι₀ (translateCLM (quadWeightedLpOneToAEEqFunLM d) x f)) z‖ * quadWeight d z)
        volume :=
      WeightedLpOne.integrable_norm_mul (continuous_quadWeight d).measurable (quadWeight_pos d) _
    have hf_int : Integrable (fun z ↦ ‖(ι₀ f) z‖ * quadWeight d z) volume :=
      WeightedLpOne.integrable_norm_mul (continuous_quadWeight d).measurable (quadWeight_pos d) f
    have hint_rhs : Integrable
        (fun z ↦ ‖(ι₀ f) (z - x)‖ * ((2 * quadWeight d x) * quadWeight d (z - x))) volume :=
      (hmp.integrable_comp_of_integrable (hf_int.const_mul (2 * quadWeight d x))).congr
        (Eventually.of_forall fun z ↦ by dsimp only [Function.comp_apply]; ring)
    have hcomp_eq : (∫ z, (fun y ↦ ‖(ι₀ f) y‖ * quadWeight d y) (z - x) ∂volume) =
        ∫ y, ‖(ι₀ f) y‖ * quadWeight d y ∂volume :=
      hmp.integral_comp (measurableEmbedding_subRight x)
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖(ι₀ f) y‖ * quadWeight d y)
    rw [WeightedLpOne.norm_eq_integral (continuous_quadWeight d).measurable (quadWeight_pos d)]
    calc ∫ z, ‖(ι₀ (translateCLM (quadWeightedLpOneToAEEqFunLM d) x f)) z‖ * quadWeight d z ∂volume
        ≤ ∫ z, ‖(ι₀ f) (z - x)‖ * ((2 * quadWeight d x) * quadWeight d (z - x)) ∂volume :=
          integral_mono_ae hint_lhs hint_rhs htr'
      _ = (2 * quadWeight d x) * ∫ z, (fun y ↦ ‖(ι₀ f) y‖ * quadWeight d y) (z - x) ∂volume := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
      _ = (2 * quadWeight d x) * ‖f‖ := by
          rw [hcomp_eq, ← WeightedLpOne.norm_eq_integral (continuous_quadWeight d).measurable
            (quadWeight_pos d) f]
  norm_modulate_le s f := by
    rw [one_mul, norm_modulateSolidCLM]

end DoubleModules

end Papers.arxiv_2410_04437
