module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assèkè Y. Tissinam, Abudulaï Issa, Yaogan
   Mensah, "Weighted Gelfand pairs, weighted spherical Fourier transform and multipliers",
   arXiv:2406.03613, https://arxiv.org/abs/2406.03613. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03613.Weights
public import Papers.arxiv_2406_03613.Semisimple
public import TauCeti.Analysis.Normed.Algebra.DoubleCentralizer

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.CStarAlgebra.Action.Convolution.ApproximateUnit
import TauCeti.Analysis.Normed.Ring.ApproximateUnit
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Measure.Weighted
import TauCeti.Topology.ApproximateUnit

/-!
# Weighted Group Algebras and Multipliers

This module formalizes Section 2.1 of *Weighted Gelfand pairs, weighted spherical Fourier transform
and multipliers* (`arXiv:2406.03613`): the weighted group algebra $\mathcal{L}^1_\omega(G)$, its
isometric algebra isomorphism onto the classical group algebra `GroupL1 μ`, the weighted
translation operators $\Gamma_\omega^s$, the $K$-bi-invariant projection $f^\sharp$ on
$\mathcal{L}^1_\omega(G)$, and the multiplier characterization theorem on locally compact abelian
groups (Definition 2.2 and Theorem 2.3).

## Main declarations

* `Papers.arxiv_2406_03613.weightedMeasure`, `Papers.arxiv_2406_03613.WeightedL1`: the
  weighted measure $\omega\,d\mu$ and Banach convolution algebra $\mathcal{L}^1_\omega(G)$.
* `Papers.arxiv_2406_03613.WeightedL1.mulWeightLI`,
  `Papers.arxiv_2406_03613.WeightedL1.mulWeightGroupL1`,
  `Papers.arxiv_2406_03613.WeightedL1.mulWeightAlgHom`,
  `Papers.arxiv_2406_03613.WeightedL1.ccToWeightedL1`: isometric linear/algebra equivalences
  $\mathcal{M}_\omega : \mathcal{L}^1_\omega(G) \simeq \mathcal{L}^1(G)$ and dense embedding of
  $C_c(G, \mathbb{C})$.
* `Papers.arxiv_2406_03613.WeightedL1.exists_isApproximateUnit`,
  `Papers.arxiv_2406_03613.WeightedL1.instFaithfulSMul`,
  `Papers.arxiv_2406_03613.WeightedL1.weightedTranslateL1`: contractive approximate identity,
  faithfulness, and weighted translations $\Gamma_\omega^s$.
* `Papers.arxiv_2406_03613.WeightedL1.biInvariantProjWeightedL1`: contractive $K$-bi-invariant
  averaging projection on $\mathcal{L}^1_\omega(G)$ for a $K$-bi-invariant weight $\omega$.
* `Papers.arxiv_2406_03613.IsGroupMultiplier`, `Papers.arxiv_2406_03613.GroupMultiplier`,
  `Papers.arxiv_2406_03613.isGroupMultiplier_iff_forall_mul_eq`: Definition 2.2 multipliers
  (bounded linear operators commuting with all $\Gamma_\omega^s$) and Theorem 2.3's module-map
  characterization on abelian groups.

## Source correspondence

* `main.tex` (Section 2.1): weighted group algebra
  $\mathcal{L}^1_\omega(G)$, $\Gamma_\omega^s$, Definition 2.2, and Theorem 2.3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped CompactlySupported ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2406_03613

/-! ### 1. Weighted Measure and the Banach Space `WeightedL1 μ ω` -/

section WeightedMeasureSection

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

/-- The weighted measure `ω dμ` defined via `MeasureTheory.Measure.withDensity`. -/
def weightedMeasure (μ : Measure G) (ω : Weight G) : Measure G :=
  μ.withDensity (fun x => (ω.toNNReal x : ℝ≥0∞))

theorem weightedMeasure_def (μ : Measure G) (ω : Weight G) :
    weightedMeasure μ ω = μ.withDensity (fun x => (ω.toNNReal x : ℝ≥0∞)) := rfl

variable [OpensMeasurableSpace G]

theorem ae_weightedMeasure_iff (μ : Measure G) (ω : Weight G) {p : G → Prop} :
    (∀ᵐ x ∂weightedMeasure μ ω, p x) ↔ ∀ᵐ x ∂μ, p x := by
  rw [weightedMeasure_def, ae_withDensity_iff ω.measurable_toNNReal.coe_nnreal_ennreal]
  exact ⟨fun h => h.mono fun x hx => hx (ENNReal.coe_ne_zero.2 (ω.toNNReal_ne_zero x)),
    fun h => h.mono fun x hx _ => hx⟩

theorem ae_eq_weightedMeasure_iff (μ : Measure G) (ω : Weight G) {E : Type*} {f g : G → E} :
    f =ᵐ[weightedMeasure μ ω] g ↔ f =ᵐ[μ] g :=
  ae_weightedMeasure_iff μ ω

theorem integrable_weightedMeasure_iff (μ : Measure G) (ω : Weight G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} :
    Integrable f (weightedMeasure μ ω) ↔ Integrable (mulWeight ω f) μ := by
  rw [weightedMeasure_def, integrable_withDensity_iff_integrable_smul ω.measurable_toNNReal]
  rfl

theorem integral_weightedMeasure_eq (μ : Measure G) (ω : Weight G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : G → E) :
    ∫ x, f x ∂weightedMeasure μ ω = ∫ x, mulWeight ω f x ∂μ := by
  rw [weightedMeasure_def, integral_withDensity_eq_integral_smul ω.measurable_toNNReal]
  rfl

end WeightedMeasureSection

/-- The weighted Lebesgue space `𝓛¹_ω(G) = L¹(G, ω dμ; ℂ)` as a dedicated type wrapper around
`Lp ℂ 1 (weightedMeasure μ ω)` carrying the weighted convolution product. -/
@[ext]
structure WeightedL1 {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) (ω : Weight G) where
  /-- Underlying `L¹` class with respect to `weightedMeasure μ ω`. -/
  toLp : Lp ℂ 1 (weightedMeasure μ ω)

namespace WeightedL1

section Core

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} {ω : Weight G}

@[simp] theorem toLp_mk (u : Lp ℂ 1 (weightedMeasure μ ω)) :
    (WeightedL1.mk u).toLp = u := rfl

@[simp] theorem mk_toLp (f : WeightedL1 μ ω) : WeightedL1.mk f.toLp = f := rfl

theorem toLp_injective : Function.Injective (WeightedL1.toLp : WeightedL1 μ ω → _) :=
  fun _ _ h => WeightedL1.ext h

/-- Pointwise representative coercion `WeightedL1 μ ω → G → ℂ`, inherited from `Lp`. -/
instance : CoeFun (WeightedL1 μ ω) (fun _ => G → ℂ) where
  coe f := f.toLp

variable (μ ω) in
/-- Equivalence between `WeightedL1 μ ω` and `Lp ℂ 1 (weightedMeasure μ ω)`. -/
def toLpEquiv : WeightedL1 μ ω ≃ Lp ℂ 1 (weightedMeasure μ ω) where
  toFun := WeightedL1.toLp
  invFun := WeightedL1.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem toLpEquiv_apply (f : WeightedL1 μ ω) : toLpEquiv μ ω f = f.toLp := rfl

@[simp]
theorem toLpEquiv_symm_apply (f : Lp ℂ 1 (weightedMeasure μ ω)) :
    (toLpEquiv μ ω).symm f = ⟨f⟩ := rfl

instance : AddCommGroup (WeightedL1 μ ω) := (toLpEquiv μ ω).addCommGroup

instance : Module ℂ (WeightedL1 μ ω) :=
  AddEquiv.module ℂ { toEquiv := toLpEquiv μ ω, map_add' := fun _ _ => rfl }

instance : Module ℝ (WeightedL1 μ ω) :=
  AddEquiv.module ℝ { toEquiv := toLpEquiv μ ω, map_add' := fun _ _ => rfl }

instance : SMulCommClass ℝ ℂ (WeightedL1 μ ω) :=
  ⟨fun r c f => WeightedL1.ext (smul_comm r c f.toLp)⟩

instance : IsScalarTower ℝ ℂ (WeightedL1 μ ω) :=
  ⟨fun r c f => WeightedL1.ext (smul_assoc r c f.toLp)⟩

variable (μ ω) in
/-- Underlying `ℂ`-linear map `WeightedL1 μ ω →ₗ[ℂ] Lp ℂ 1 (weightedMeasure μ ω)`. -/
def toLpLinear : WeightedL1 μ ω →ₗ[ℂ] Lp ℂ 1 (weightedMeasure μ ω) where
  toFun := WeightedL1.toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toLpLinear_apply (f : WeightedL1 μ ω) : toLpLinear μ ω f = f.toLp := rfl

instance : NormedAddCommGroup (WeightedL1 μ ω) :=
  @NormedAddCommGroup.ofSeparation (WeightedL1 μ ω)
    (.induced _ _ (toLpLinear μ ω).toAddMonoidHom)
    fun _ hf => toLp_injective <| norm_eq_zero.mp hf

instance : NormedSpace ℂ (WeightedL1 μ ω) := .induced ℂ _ _ (toLpLinear μ ω)

instance : NormedSpace ℝ (WeightedL1 μ ω) :=
  .induced ℝ _ _ ((toLpLinear μ ω).restrictScalars ℝ)

variable (μ ω) in
/-- The linear isometric equivalence `WeightedL1 μ ω ≃ₗᵢ[ℂ] Lp ℂ 1 (weightedMeasure μ ω)`. -/
def toLpLI : WeightedL1 μ ω ≃ₗᵢ[ℂ] Lp ℂ 1 (weightedMeasure μ ω) where
  toFun := WeightedL1.toLp
  invFun := WeightedL1.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] theorem toLpLI_apply (f : WeightedL1 μ ω) : toLpLI μ ω f = f.toLp := rfl
@[simp] theorem toLpLI_symm_apply (f : Lp ℂ 1 (weightedMeasure μ ω)) :
    (toLpLI μ ω).symm f = ⟨f⟩ := rfl
@[simp] theorem norm_def (f : WeightedL1 μ ω) : ‖f‖ = ‖f.toLp‖ := rfl
@[simp] theorem toLp_zero : (0 : WeightedL1 μ ω).toLp = 0 := rfl
@[simp] theorem toLp_add (f g : WeightedL1 μ ω) : (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] theorem toLp_sub (f g : WeightedL1 μ ω) : (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] theorem toLp_neg (f : WeightedL1 μ ω) : (-f).toLp = -f.toLp := rfl
@[simp] theorem toLp_smul (c : ℂ) (f : WeightedL1 μ ω) : (c • f).toLp = c • f.toLp := rfl

instance : CompleteSpace (WeightedL1 μ ω) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
      ((toLpLI μ ω).isometry.uniformContinuous.comp_cauchySeq hu)
    exact ⟨⟨l⟩, by simpa [Metric.tendsto_atTop, dist_eq_norm] using Metric.tendsto_atTop.mp hl⟩

theorem integrable_coeFn (f : WeightedL1 μ ω) :
    Integrable (f : G → ℂ) (weightedMeasure μ ω) :=
  L1.integrable_coeFn f.toLp

theorem integrable_mulWeight_coeFn (f : WeightedL1 μ ω) :
    Integrable (mulWeight ω (f : G → ℂ)) μ :=
  (integrable_weightedMeasure_iff μ ω).1 f.integrable_coeFn

theorem norm_eq_integral_mul_weight (f : WeightedL1 μ ω) :
    ‖f‖ = ∫ x, ‖f x‖ * ω x ∂μ := by
  rw [norm_def, L1.norm_eq_integral_norm, integral_weightedMeasure_eq]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [mulWeight_apply]
  rw [smul_eq_mul, mul_comm]

theorem ext_ae {f g : WeightedL1 μ ω} (h : (f : G → ℂ) =ᵐ[μ] g) : f = g := by
  ext1; exact Lp.ext ((ae_eq_weightedMeasure_iff μ ω).2 h)

theorem integrable_divWeight_weightedMeasure (μ : Measure G) (ω : Weight G)
    (u : Lp ℂ 1 μ) : Integrable (divWeight ω (u : G → ℂ)) (weightedMeasure μ ω) := by
  rw [integrable_weightedMeasure_iff]
  refine (L1.integrable_coeFn u).congr (.of_forall fun x => ?_)
  exact (congrFun (mulWeight_divWeight ω (u : G → ℂ)) x).symm

variable (μ ω) in
/-- The linear isometric isomorphism `𝓜_ω : 𝓛¹_ω(G) ≃ₗᵢ[ℂ] L¹(G)` sending `f ↦ ω • f`. -/
def mulWeightLI : WeightedL1 μ ω ≃ₗᵢ[ℂ] Lp ℂ 1 μ where
  toFun f := f.integrable_mulWeight_coeFn.toL1 (mulWeight ω f)
  invFun u := ⟨(integrable_divWeight_weightedMeasure μ ω u).toL1 (divWeight ω u)⟩
  left_inv f := by
    apply ext_ae
    have h1 : ((integrable_divWeight_weightedMeasure μ ω
        (f.integrable_mulWeight_coeFn.toL1 (mulWeight ω f))).toL1
          (divWeight ω (f.integrable_mulWeight_coeFn.toL1 (mulWeight ω f))) : G → ℂ) =ᵐ[μ]
        divWeight ω (f.integrable_mulWeight_coeFn.toL1 (mulWeight ω f)) :=
      (ae_eq_weightedMeasure_iff μ ω).1
        (integrable_divWeight_weightedMeasure μ ω _).coeFn_toL1
    have h2 : (f.integrable_mulWeight_coeFn.toL1 (mulWeight ω f) : G → ℂ) =ᵐ[μ]
        mulWeight ω f :=
      f.integrable_mulWeight_coeFn.coeFn_toL1
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, divWeight_apply, hx2, mulWeight_apply, smul_smul,
      inv_mul_cancel₀ (ω.ne_zero x), one_smul]
  right_inv u := by
    apply Lp.ext
    let fu : WeightedL1 μ ω :=
      ⟨(integrable_divWeight_weightedMeasure μ ω u).toL1 (divWeight ω u)⟩
    have h1 := fu.integrable_mulWeight_coeFn.coeFn_toL1
    have h2 : (fu : G → ℂ) =ᵐ[μ] divWeight ω u :=
      (ae_eq_weightedMeasure_iff μ ω).1
        (integrable_divWeight_weightedMeasure μ ω u).coeFn_toL1
    filter_upwards [h1, h2] with x hx1 hx2
    change (fu.integrable_mulWeight_coeFn.toL1 (mulWeight ω fu) : G → ℂ) x = (u : G → ℂ) x
    rw [hx1, mulWeight_apply, hx2, divWeight_apply, smul_smul, mul_inv_cancel₀ (ω.ne_zero x),
      one_smul]
  map_add' f g := by
    apply Lp.ext
    filter_upwards [f.integrable_mulWeight_coeFn.coeFn_toL1,
      g.integrable_mulWeight_coeFn.coeFn_toL1, (f + g).integrable_mulWeight_coeFn.coeFn_toL1,
      Lp.coeFn_add (f.integrable_mulWeight_coeFn.toL1 (mulWeight ω f))
        (g.integrable_mulWeight_coeFn.toL1 (mulWeight ω g)),
      (ae_eq_weightedMeasure_iff μ ω).1 (Lp.coeFn_add f.toLp g.toLp)]
      with x hf hg hfg hadd hfadd
    change ((f + g).integrable_mulWeight_coeFn.toL1 (mulWeight ω ⇑(f + g)) : G → ℂ) x = _ at hfg
    change (_ : G → ℂ) x = _ at hadd
    rw [hfg, hadd, Pi.add_apply, hf, hg, mulWeight_apply, mulWeight_apply, mulWeight_apply]
    change ω x • ((f + g).toLp : G → ℂ) x = ω x • (f.toLp : G → ℂ) x + ω x • (g.toLp : G → ℂ) x
    rw [toLp_add, hfadd, Pi.add_apply, smul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [f.integrable_mulWeight_coeFn.coeFn_toL1,
      (c • f).integrable_mulWeight_coeFn.coeFn_toL1,
      Lp.coeFn_smul c (f.integrable_mulWeight_coeFn.toL1 (mulWeight ω f)),
      (ae_eq_weightedMeasure_iff μ ω).1 (Lp.coeFn_smul c f.toLp)] with x hf hcf hsmul hfsmul
    change ((c • f).integrable_mulWeight_coeFn.toL1 (mulWeight ω ⇑(c • f)) : G → ℂ) x = _ at hcf
    change (_ : G → ℂ) x = _ at hsmul
    rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, mulWeight_apply, mulWeight_apply]
    change ω x • ((c • f).toLp : G → ℂ) x = c • (ω x • (f.toLp : G → ℂ) x)
    rw [toLp_smul, hfsmul, Pi.smul_apply, smul_comm]
  norm_map' f := by
    change ‖f.integrable_mulWeight_coeFn.toL1 (mulWeight ω f)‖ = ‖f‖
    rw [L1.norm_eq_integral_norm, norm_eq_integral_mul_weight]
    refine integral_congr_ae ?_
    filter_upwards [f.integrable_mulWeight_coeFn.coeFn_toL1] with x hx
    change ‖(f.integrable_mulWeight_coeFn.toL1 (mulWeight ω f) : G → ℂ) x‖ =
      ‖(f.toLp : G → ℂ) x‖ * ω x
    rw [hx, mulWeight_apply, norm_smul, Real.norm_of_nonneg (ω.nonneg x), mul_comm]

@[simp]
theorem coeFn_mulWeightLI (f : WeightedL1 μ ω) :
    (mulWeightLI μ ω f : G → ℂ) =ᵐ[μ] mulWeight ω f := by
  simpa [mulWeightLI] using f.integrable_mulWeight_coeFn.coeFn_toL1

@[simp]
theorem coeFn_mulWeightLI_symm (u : Lp ℂ 1 μ) :
    ((mulWeightLI μ ω).symm u : G → ℂ) =ᵐ[μ] divWeight ω u := by
  have h : (((mulWeightLI μ ω).symm u : WeightedL1 μ ω) : G → ℂ) =
      ((integrable_divWeight_weightedMeasure μ ω u).toL1 (divWeight ω u) : G → ℂ) := rfl
  rw [h]
  exact (ae_eq_weightedMeasure_iff μ ω).1
    (integrable_divWeight_weightedMeasure μ ω u).coeFn_toL1

variable (μ ω) in
/-- Linear isometric isomorphism `WeightedL1 μ ω ≃ₗᵢ[ℂ] GroupL1 μ`. -/
def mulWeightGroupL1 : WeightedL1 μ ω ≃ₗᵢ[ℂ] GroupL1 μ :=
  (mulWeightLI μ ω).trans (GroupL1.toLpLI μ).symm

@[simp]
theorem toLp_mulWeightGroupL1 (f : WeightedL1 μ ω) :
    (mulWeightGroupL1 μ ω f).toLp = mulWeightLI μ ω f := rfl

@[simp]
theorem mulWeightGroupL1_symm_toLp (u : GroupL1 μ) :
    (mulWeightGroupL1 μ ω).symm u = (mulWeightLI μ ω).symm u.toLp := rfl

theorem integrable_mulWeightCc [IsFiniteMeasureOnCompacts μ] (ω : Weight G)
    (f : C_c(G, ℂ)) : Integrable (mulWeightCc ω f : G → ℂ) μ :=
  (mulWeightCc ω f).continuous.integrable_of_hasCompactSupport (mulWeightCc ω f).hasCompactSupport

variable (μ ω) in
/-- Embedding of `C_c(G, ℂ)` into `WeightedL1 μ ω`. -/
def ccToWeightedL1 [IsFiniteMeasureOnCompacts μ] :
    C_c(G, ℂ) →ₗ[ℂ] WeightedL1 μ ω where
  toFun f := (mulWeightLI μ ω).symm ((integrable_mulWeightCc ω f).toL1 (mulWeightCc ω f))
  map_add' f g := by
    rw [← map_add]; congr 1
    have hadd : (mulWeightCc ω (f + g) : G → ℂ) = (mulWeightCc ω f : G → ℂ) + mulWeightCc ω g := by
      ext x; simp [smul_add]
    exact Lp.ext (by
      filter_upwards [(integrable_mulWeightCc (μ := μ) ω (f + g)).coeFn_toL1,
        (integrable_mulWeightCc (μ := μ) ω f).coeFn_toL1,
        (integrable_mulWeightCc (μ := μ) ω g).coeFn_toL1,
        Lp.coeFn_add ((integrable_mulWeightCc (μ := μ) ω f).toL1 (mulWeightCc ω f))
          ((integrable_mulWeightCc (μ := μ) ω g).toL1 (mulWeightCc ω g))] with x h1 h2 h3 h4
      rw [h1, h4, Pi.add_apply, h2, h3, congrFun hadd x]; rfl)
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]; congr 1
    have hsmul : (mulWeightCc ω (c • f) : G → ℂ) = c • (mulWeightCc ω f : G → ℂ) := by
      ext x; simp [Complex.real_smul, mul_left_comm]
    exact Lp.ext (by
      filter_upwards [(integrable_mulWeightCc (μ := μ) ω (c • f)).coeFn_toL1,
        (integrable_mulWeightCc (μ := μ) ω f).coeFn_toL1,
        Lp.coeFn_smul c ((integrable_mulWeightCc (μ := μ) ω f).toL1 (mulWeightCc ω f))]
        with x h1 h2 h3
      rw [h1, h3, Pi.smul_apply, h2, congrFun hsmul x]; rfl)

@[simp]
theorem mulWeightLI_ccToWeightedL1 [IsFiniteMeasureOnCompacts μ] (f : C_c(G, ℂ)) :
    mulWeightLI μ ω (ccToWeightedL1 μ ω f) =
      (integrable_mulWeightCc (μ := μ) ω f).toL1 (mulWeightCc ω f) :=
  (mulWeightLI μ ω).apply_symm_apply _

@[simp]
theorem coeFn_ccToWeightedL1 [IsFiniteMeasureOnCompacts μ] (f : C_c(G, ℂ)) :
    (ccToWeightedL1 μ ω f : G → ℂ) =ᵐ[μ] f := by
  have h1 := coeFn_mulWeightLI (μ := μ) (ω := ω) (ccToWeightedL1 μ ω f)
  have h2 := (integrable_mulWeightCc (μ := μ) ω f).coeFn_toL1
  rw [mulWeightLI_ccToWeightedL1] at h1
  filter_upwards [h1, h2] with x hx1 hx2
  have hx := hx1.symm.trans hx2
  simp only [mulWeight_apply, Complex.real_smul] at hx
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ω.ne_zero x)) hx

theorem norm_ccToWeightedL1 [IsFiniteMeasureOnCompacts μ] (f : C_c(G, ℂ)) :
    ‖ccToWeightedL1 μ ω f‖ = ∫ x, ‖f x‖ * ω x ∂μ := by
  rw [norm_eq_integral_mul_weight]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ccToWeightedL1 f] with x hx; rw [hx]

theorem ccToWeightedL1_injective [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] :
    Function.Injective (ccToWeightedL1 μ ω) := by
  intro f g h
  have hae : (f : G → ℂ) =ᵐ[μ] g :=
    (coeFn_ccToWeightedL1 f).symm.trans (h ▸ coeFn_ccToWeightedL1 g)
  exact CompactlySupportedContinuousMap.ext fun x =>
    congrFun (Measure.eq_of_ae_eq hae f.continuous g.continuous) x

theorem denseRange_ccToWeightedL1 [R1Space G] [WeaklyLocallyCompactSpace G]
    [BorelSpace G] [μ.Regular] : DenseRange (ccToWeightedL1 μ ω) := by
  have hd : DenseRange (fun f : C_c(G, ℂ) =>
      (integrable_mulWeightCc (μ := μ) ω f).toL1 (mulWeightCc ω f)) := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro u; rw [Metric.mem_closure_iff]; intro ε hε
    have hd_lp := Lp.dense_setOf_continuous_hasCompactSupport (X := G) (E := ℂ) (μ := μ)
      (p := 1) ENNReal.one_ne_top
    obtain ⟨v, hdist, g, hgc, hgs, hvg⟩ := Metric.dense_iff.1 hd_lp u ε hε
    let fc : C_c(G, ℂ) := divWeightCc ω ⟨⟨g, hgc⟩, hgs⟩
    refine ⟨_, ⟨fc, rfl⟩, ?_⟩
    have hfv : (integrable_mulWeightCc (μ := μ) ω fc).toL1 (mulWeightCc ω fc) = v := by
      apply Lp.ext
      filter_upwards [(integrable_mulWeightCc (μ := μ) ω fc).coeFn_toL1, hvg] with x hx1 hx2
      have hfc_eq : mulWeightCc ω fc = ⟨⟨g, hgc⟩, hgs⟩ :=
        (mulWeightCcEquiv (𝕜 := ℂ) ω).apply_symm_apply _
      rw [hx1, hfc_eq, hx2]; rfl
    dsimp only; rwa [hfv, dist_comm]
  have hcomp : (ccToWeightedL1 μ ω : C_c(G, ℂ) → WeightedL1 μ ω) =
      (mulWeightLI μ ω).symm ∘ (fun f : C_c(G, ℂ) =>
        (integrable_mulWeightCc (μ := μ) ω f).toL1 (mulWeightCc ω f)) := by
    ext f; rfl
  rw [hcomp]
  exact (mulWeightLI μ ω).symm.surjective.denseRange.comp hd (mulWeightLI μ ω).symm.continuous

end Core

section Algebra

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.Regular] in
@[simp]
theorem mulWeightGroupL1_ccToWeightedL1 (f : C_c(G, ℂ)) :
    mulWeightGroupL1 μ ω (ccToWeightedL1 μ ω f) = ccToGroupL1 μ (mulWeightCc ω f) := by
  apply GroupL1.ext
  rw [toLp_mulWeightGroupL1, mulWeightLI_ccToWeightedL1]
  refine Lp.ext <| ((integrable_mulWeightCc (μ := μ) ω f).coeFn_toL1).trans ?_
  exact (coeFn_ccToGroupL1 (μ := μ) (mulWeightCc ω f)).symm

/-- Convolution product on `WeightedL1 μ ω`, transported along `mulWeightLI μ ω` from
`MeasureTheory.Lp.convolutionL μ 1 ENNReal.one_ne_top`. -/
instance : Mul (WeightedL1 μ ω) where
  mul f g := (mulWeightLI μ ω).symm
    (Lp.convolutionL μ 1 ENNReal.one_ne_top (mulWeightLI μ ω f) (mulWeightLI μ ω g))

theorem mul_def (f g : WeightedL1 μ ω) :
    f * g = (mulWeightLI μ ω).symm
      (Lp.convolutionL μ 1 ENNReal.one_ne_top (mulWeightLI μ ω f) (mulWeightLI μ ω g)) := rfl

@[simp, grind =]
theorem mulWeightLI_mul (f g : WeightedL1 μ ω) :
    mulWeightLI μ ω (f * g) =
      Lp.convolutionL μ 1 ENNReal.one_ne_top (mulWeightLI μ ω f) (mulWeightLI μ ω g) :=
  (mulWeightLI μ ω).apply_symm_apply _

@[simp, grind =]
theorem mulWeightGroupL1_mul (f g : WeightedL1 μ ω) :
    mulWeightGroupL1 μ ω (f * g) = mulWeightGroupL1 μ ω f * mulWeightGroupL1 μ ω g := by
  apply GroupL1.ext
  rw [toLp_mulWeightGroupL1, mulWeightLI_mul, GroupL1.toLp_mul]
  rfl

instance : NonUnitalRing (WeightedL1 μ ω) where
  left_distrib f g h := by
    apply (mulWeightLI μ ω).injective
    rw [mulWeightLI_mul, map_add (mulWeightLI μ ω) g h,
      map_add (mulWeightLI μ ω) (f * g) (f * h), mulWeightLI_mul, mulWeightLI_mul, map_add]
  right_distrib f g h := by
    apply (mulWeightLI μ ω).injective
    rw [mulWeightLI_mul, map_add (mulWeightLI μ ω) f g,
      map_add (mulWeightLI μ ω) (f * h) (g * h), mulWeightLI_mul, mulWeightLI_mul]
    exact (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top).map_add₂ _ _ _
  zero_mul f := by
    apply (mulWeightLI μ ω).injective
    rw [mulWeightLI_mul, map_zero (mulWeightLI μ ω)]
    exact (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top).map_zero₂ _
  mul_zero f := by
    apply (mulWeightLI μ ω).injective
    rw [mulWeightLI_mul, map_zero (mulWeightLI μ ω)]
    exact map_zero _
  mul_assoc f g h := by
    apply (mulWeightLI μ ω).injective
    simp only [mulWeightLI_mul]
    exact Lp.convolutionL_assoc _ _ _

instance : IsScalarTower ℂ (WeightedL1 μ ω) (WeightedL1 μ ω) where
  smul_assoc c f g := by
    apply (mulWeightLI μ ω).injective
    change mulWeightLI μ ω ((c • f) * g) = mulWeightLI μ ω (c • (f * g))
    rw [map_smul, mulWeightLI_mul, mulWeightLI_mul, map_smul]
    exact (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top).map_smul₂ c _ _

instance : SMulCommClass ℂ (WeightedL1 μ ω) (WeightedL1 μ ω) where
  smul_comm c f g := by
    apply (mulWeightLI μ ω).injective
    change mulWeightLI μ ω (c • (f * g)) = mulWeightLI μ ω (f * (c • g))
    rw [map_smul, mulWeightLI_mul, mulWeightLI_mul, map_smul]
    exact (map_smul (Lp.convolutionL μ 1 ENNReal.one_ne_top (mulWeightLI μ ω f)) c _).symm

instance : NonUnitalNormedRing (WeightedL1 μ ω) :=
  let semiRing : NonUnitalSeminormedRing (WeightedL1 μ ω) :=
    { __ := (inferInstance : SeminormedAddCommGroup (WeightedL1 μ ω))
      __ := (inferInstance : NonUnitalRing (WeightedL1 μ ω))
      norm_mul_le f g := by
        change ‖f * g‖ ≤ ‖f‖ * ‖g‖
        rw [← (mulWeightLI μ ω).norm_map, mulWeightLI_mul]
        simpa only [(mulWeightLI μ ω).norm_map] using
          Lp.norm_convolutionL_apply_le (mulWeightLI μ ω f) (mulWeightLI μ ω g) }
  { __ := semiRing, __ := (inferInstance : NormedAddCommGroup (WeightedL1 μ ω)) }

variable (μ ω) in
/-- `mulWeightGroupL1` bundled as a nonunital `ℂ`-algebra homomorphism
`WeightedL1 μ ω →ₙₐ[ℂ] GroupL1 μ`. -/
def mulWeightAlgHom : WeightedL1 μ ω →ₙₐ[ℂ] GroupL1 μ where
  toFun := mulWeightGroupL1 μ ω
  map_zero' := map_zero (mulWeightGroupL1 μ ω)
  map_add' := map_add (mulWeightGroupL1 μ ω)
  map_smul' := map_smul (mulWeightGroupL1 μ ω)
  map_mul' := mulWeightGroupL1_mul

variable (μ ω) in
/-- Inverse nonunital `ℂ`-algebra homomorphism `GroupL1 μ →ₙₐ[ℂ] WeightedL1 μ ω`. -/
def mulWeightAlgHomInv : GroupL1 μ →ₙₐ[ℂ] WeightedL1 μ ω where
  toFun := (mulWeightGroupL1 μ ω).symm
  map_zero' := map_zero (mulWeightGroupL1 μ ω).symm
  map_add' := map_add (mulWeightGroupL1 μ ω).symm
  map_smul' := map_smul (mulWeightGroupL1 μ ω).symm
  map_mul' u v := (mulWeightGroupL1 μ ω).injective (by
    rw [(mulWeightGroupL1 μ ω).apply_symm_apply, mulWeightGroupL1_mul,
      (mulWeightGroupL1 μ ω).apply_symm_apply, (mulWeightGroupL1 μ ω).apply_symm_apply])

@[simp]
theorem mulWeightAlgHom_apply (f : WeightedL1 μ ω) :
    mulWeightAlgHom μ ω f = mulWeightGroupL1 μ ω f := rfl

@[simp]
theorem mulWeightAlgHomInv_apply (u : GroupL1 μ) :
    mulWeightAlgHomInv μ ω u = (mulWeightGroupL1 μ ω).symm u := rfl

theorem mulWeightAlgHomInv_mulWeightAlgHom (f : WeightedL1 μ ω) :
    mulWeightAlgHomInv μ ω (mulWeightAlgHom μ ω f) = f :=
  (mulWeightGroupL1 μ ω).symm_apply_apply f

theorem mulWeightAlgHom_mulWeightAlgHomInv (u : GroupL1 μ) :
    mulWeightAlgHom μ ω (mulWeightAlgHomInv μ ω u) = u :=
  (mulWeightGroupL1 μ ω).apply_symm_apply u

@[simp]
theorem ccToWeightedL1_mul (f g : C_c(G, ℂ)) :
    ccToWeightedL1 μ ω (weightedConvCc μ ω f g) =
      ccToWeightedL1 μ ω f * ccToWeightedL1 μ ω g := by
  apply (mulWeightLI μ ω).injective
  rw [mulWeightLI_ccToWeightedL1, mulWeightLI_mul,
    mulWeightLI_ccToWeightedL1, mulWeightLI_ccToWeightedL1]
  have hf1 : (integrable_mulWeightCc (μ := μ) ω f).toL1 (mulWeightCc ω f) =
      ((mulWeightCc ω f).continuous.integrable_of_hasCompactSupport
        (mulWeightCc ω f).hasCompactSupport).toL1 (mulWeightCc ω f).toContinuousMap := rfl
  have hg1 : (integrable_mulWeightCc (μ := μ) ω g).toL1 (mulWeightCc ω g) =
      ((mulWeightCc ω g).continuous.integrable_of_hasCompactSupport
        (mulWeightCc ω g).hasCompactSupport).toL1 (mulWeightCc ω g).toContinuousMap := rfl
  rw [hf1, hg1]
  apply Lp.ext
  have h1 := (integrable_mulWeightCc (μ := μ) ω (weightedConvCc μ ω f g)).coeFn_toL1
  have h2 := Lp.convolutionL_toL1_ae_eq (μ := μ)
    (mulWeightCc ω f).continuous (mulWeightCc ω f).hasCompactSupport
    (mulWeightCc ω g).continuous (mulWeightCc ω g).hasCompactSupport
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, mulWeightCc_weightedConvCc, hx2]; simp [MeasureTheory.haarConv_apply]

theorem coeFn_ccToWeightedL1_mul (f g : C_c(G, ℂ)) :
    ((ccToWeightedL1 μ ω f * ccToWeightedL1 μ ω g : WeightedL1 μ ω) : G → ℂ) =ᵐ[μ]
      weightedConvFun μ ω f g := by
  rw [← ccToWeightedL1_mul]
  filter_upwards [coeFn_ccToWeightedL1 (weightedConvCc μ ω f g)] with x hx
  rw [hx, weightedConvCc_apply]

open scoped ComplexOrder in
/-- Contractive two-sided approximate identity on `WeightedL1 μ ω`, transported from the
convolution algebra `C_c(G, ℂ)`. -/
theorem exists_isApproximateUnit (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (ω : Weight G) :
    ∃ l : Filter (WeightedL1 μ ω), l.IsApproximateUnit ∧ ∀ᶠ u in l, ‖u‖ ≤ 1 := by
  let α := TauCeti.CStarAction.trivial (G := G) (A := ℂ)
  obtain ⟨l₀, hl₀, hl₀_norm⟩ :=
    TauCeti.CStarAction.ConvolutionAlgebra.exists_isApproximateUnit_norm_le_one α μ
  let ι : TauCeti.CStarAction.ConvolutionAlgebra α μ → WeightedL1 μ ω :=
    fun f => (mulWeightLI μ ω).symm (TauCeti.CStarAction.ConvolutionAlgebra.toL1LI α μ f)
  have hι_mul : ∀ f g, ι (f * g) = ι f * ι g := by
    intro f g; apply (mulWeightLI μ ω).injective
    simp only [ι, (mulWeightLI μ ω).apply_symm_apply, mulWeightLI_mul,
      TauCeti.CStarAction.ConvolutionAlgebra.toL1LI_apply]
    have htoL1 (u : TauCeti.CStarAction.ConvolutionAlgebra α μ) :
        TauCeti.CStarAction.ConvolutionAlgebra.toL1 u =
          (u.ofConv.continuous.integrable_of_hasCompactSupport
            u.ofConv.hasCompactSupport).toL1 u.ofConv.toContinuousMap := by
      apply Lp.ext
      exact (TauCeti.CStarAction.ConvolutionAlgebra.coeFn_toL1 u).trans
        ((u.ofConv.continuous.integrable_of_hasCompactSupport
          u.ofConv.hasCompactSupport).coeFn_toL1).symm
    rw [htoL1 f, htoL1 g]
    apply Lp.ext
    have h1 := TauCeti.CStarAction.ConvolutionAlgebra.coeFn_toL1 (f * g)
    have h2 := Lp.convolutionL_toL1_ae_eq (μ := μ) f.ofConv.continuous
      f.ofConv.hasCompactSupport g.ofConv.continuous g.ofConv.hasCompactSupport
    filter_upwards [h1, h2] with x hx1 hx2
    change _ = ((Lp.convolutionL μ 1 ENNReal.one_ne_top _ _) : G → ℂ) x
    rw [hx1, hx2]
    simp [TauCeti.CStarAction.ConvolutionAlgebra.ofConv_mul,
      TauCeti.CStarAction.convolution_apply, α]
  let ιHom : TauCeti.CStarAction.ConvolutionAlgebra α μ →ₙ* WeightedL1 μ ω :=
    { toFun := ι, map_mul' := hι_mul }
  have hι_cont : Continuous ιHom :=
    (mulWeightLI μ ω).symm.continuous.comp
      (TauCeti.CStarAction.ConvolutionAlgebra.toL1LI α μ).continuous
  have hι_dense : DenseRange ιHom := by
    have hd_conv : DenseRange (TauCeti.CStarAction.ConvolutionAlgebra.toL1LI α μ) := by
      rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
      intro u; rw [Metric.mem_closure_iff]; intro ε hε
      have hd_lp := Lp.dense_setOf_continuous_hasCompactSupport (X := G) (E := ℂ) (μ := μ)
        (p := 1) ENNReal.one_ne_top
      obtain ⟨v, hdist, g, hgc, hgs, hvg⟩ := Metric.dense_iff.1 hd_lp u ε hε
      refine ⟨_, ⟨TauCeti.CStarAction.ConvolutionAlgebra.toConv ⟨⟨g, hgc⟩, hgs⟩, rfl⟩, ?_⟩
      have hv_eq : TauCeti.CStarAction.ConvolutionAlgebra.toL1LI α μ
          (TauCeti.CStarAction.ConvolutionAlgebra.toConv ⟨⟨g, hgc⟩, hgs⟩ :
            TauCeti.CStarAction.ConvolutionAlgebra α μ) = v := by
        apply Lp.ext
        filter_upwards [TauCeti.CStarAction.ConvolutionAlgebra.coeFn_toL1
          (TauCeti.CStarAction.ConvolutionAlgebra.toConv ⟨⟨g, hgc⟩, hgs⟩ :
            TauCeti.CStarAction.ConvolutionAlgebra α μ), hvg] with x hx1 hx2
        rw [TauCeti.CStarAction.ConvolutionAlgebra.toL1LI_apply, hx1, hx2]; rfl
      rwa [hv_eq, dist_comm]
    exact (mulWeightLI μ ω).symm.surjective.denseRange.comp hd_conv
      (mulWeightLI μ ω).symm.continuous
  have hbound : ∀ᶠ e in l₀, ‖ιHom e‖ ≤ 1 := by
    filter_upwards [hl₀_norm] with e he
    have hnorm : ‖ιHom e‖ = ‖e‖ := by
      change ‖(mulWeightLI μ ω).symm (TauCeti.CStarAction.ConvolutionAlgebra.toL1LI α μ e)‖ = ‖e‖
      rw [(mulWeightLI μ ω).symm.norm_map,
        (TauCeti.CStarAction.ConvolutionAlgebra.toL1LI α μ).norm_map]
    exact hnorm ▸ he
  refine ⟨l₀.map ιHom, hl₀.map_of_denseRange ιHom hι_cont hι_dense hbound, ?_⟩
  simpa only [Filter.eventually_map] using hbound

instance instFaithfulSMul : FaithfulSMul (WeightedL1 μ ω) (WeightedL1 μ ω) := by
  obtain ⟨l, hl, _⟩ := exists_isApproximateUnit μ ω
  have : l.NeBot := hl.neBot
  exact TauCeti.faithfulSMul_of_tendsto_mul_left fun a => hl.tendsto_mul_left a

instance instFaithfulSMulMulOpposite :
    FaithfulSMul (WeightedL1 μ ω)ᵐᵒᵖ (WeightedL1 μ ω) := by
  obtain ⟨l, hl, _⟩ := exists_isApproximateUnit μ ω
  have : l.NeBot := hl.neBot
  exact TauCeti.faithfulSMul_mulOpposite_of_tendsto_mul_right fun a => hl.tendsto_mul_right a

variable (μ ω) in
/-- Weighted left translation `Γ_ω^s` on `WeightedL1 μ ω` as a group homomorphism into linear
isometric equivalences. -/
def weightedTranslateL1 : G →* (WeightedL1 μ ω ≃ₗᵢ[ℂ] WeightedL1 μ ω) where
  toFun s := ((mulWeightLI μ ω).trans (Lp.leftTranslation μ 1 ℂ s)).trans (mulWeightLI μ ω).symm
  map_one' := by ext f; simp
  map_mul' s t := by ext f; simp [map_mul]

@[simp]
theorem mulWeightLI_weightedTranslateL1 (s : G) (f : WeightedL1 μ ω) :
    mulWeightLI μ ω (weightedTranslateL1 μ ω s f) =
      Lp.leftTranslation μ 1 ℂ s (mulWeightLI μ ω f) := by
  simp [weightedTranslateL1]

theorem coeFn_weightedTranslateL1 (s : G) (f : WeightedL1 μ ω) :
    (weightedTranslateL1 μ ω s f : G → ℂ) =ᵐ[μ] weightedTranslateFun ω s f := by
  have h1 := coeFn_mulWeightLI (μ := μ) (ω := ω) (weightedTranslateL1 μ ω s f)
  have h2 := Lp.coeFn_leftTranslation (𝕜 := ℂ) s (mulWeightLI μ ω f)
  have h3 := (measurePreserving_mul_left μ s⁻¹).quasiMeasurePreserving.ae (coeFn_mulWeightLI f)
  rw [mulWeightLI_weightedTranslateL1] at h1
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hmul : ω x • (weightedTranslateL1 μ ω s f : G → ℂ) x =
      ω (s⁻¹ * x) • (f : G → ℂ) (s⁻¹ * x) := by
    simpa [mulWeight_apply] using hx1.symm.trans (hx2.trans hx3)
  rw [weightedTranslateFun_apply, div_eq_inv_mul, ← smul_smul, ← hmul, smul_smul,
    inv_mul_cancel₀ (ω.ne_zero x), one_smul]

theorem weightedTranslateL1_mul_left (s : G) (f g : WeightedL1 μ ω) :
    weightedTranslateL1 μ ω s (f * g) = weightedTranslateL1 μ ω s f * g := by
  apply (mulWeightLI μ ω).injective
  simp only [mulWeightLI_weightedTranslateL1, mulWeightLI_mul]
  exact Lp.leftTranslation_convolutionL s _ _

section BiInvariantProj

private lemma mulWeightCc_biInvariantAverageCc {K : Subgroup G} [CompactSpace K]
    {ω : Weight G} (hω : ω.IsBiInvariant K) (φ : C_c(G, ℂ)) :
    mulWeightCc ω (biInvariantAverageCc K φ) = biInvariantAverageCc K (mulWeightCc ω φ) := by
  ext x
  rw [mulWeightCc_apply, biInvariantAverageCc_apply, biInvariantAverageCc_apply,
    Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun k₁ => ?_)
  change (ω x : ℂ) * ∫ k₂ : K, φ ((k₁ : G) * x * (k₂ : G)) ∂haarProb K = _
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun k₂ => ?_)
  change (ω x : ℂ) * φ ((k₁ : G) * x * (k₂ : G)) = mulWeightCc ω φ ((k₁ : G) * x * (k₂ : G))
  rw [mulWeightCc_apply, Complex.real_smul, hω.mul_right ((k₁ : G) * x) k₂, hω.mul_left x k₁]

/-- Contractive `K`-bi-invariant projection on `WeightedL1 μ ω`, transported from
`biInvariantProjL1 μ K` on `GroupL1 μ`. -/
def biInvariantProjWeightedL1 (K : Subgroup G) [CompactSpace K] :
    WeightedL1 μ ω →L[ℂ] WeightedL1 μ ω :=
  ((mulWeightGroupL1 μ ω).symm.toLinearIsometry.toContinuousLinearMap.comp
    (biInvariantProjL1 μ K)).comp (mulWeightGroupL1 μ ω).toLinearIsometry.toContinuousLinearMap

@[simp]
theorem mulWeightGroupL1_biInvariantProjWeightedL1 (K : Subgroup G) [CompactSpace K]
    (f : WeightedL1 μ ω) :
    mulWeightGroupL1 μ ω (biInvariantProjWeightedL1 K f) =
      biInvariantProjL1 μ K (mulWeightGroupL1 μ ω f) := by
  change mulWeightGroupL1 μ ω ((mulWeightGroupL1 μ ω).symm
    (biInvariantProjL1 μ K (mulWeightGroupL1 μ ω f))) = _
  exact (mulWeightGroupL1 μ ω).apply_symm_apply _

theorem norm_biInvariantProjWeightedL1_le (K : Subgroup G) [CompactSpace K]
    (f : WeightedL1 μ ω) :
    ‖biInvariantProjWeightedL1 (μ := μ) (ω := ω) K f‖ ≤ ‖f‖ := by
  rw [← (mulWeightGroupL1 μ ω).norm_map, mulWeightGroupL1_biInvariantProjWeightedL1,
    ← (mulWeightGroupL1 μ ω).norm_map]
  exact (biInvariantProjL1 μ K).le_of_opNorm_le (norm_biInvariantProjL1_le_one K) _ |>.trans
    (by rw [one_mul])

theorem biInvariantProjWeightedL1_mem (K : Subgroup G) [CompactSpace K] (f : WeightedL1 μ ω) :
    mulWeightGroupL1 μ ω (biInvariantProjWeightedL1 K f) ∈ biInvariantSubalgebra μ K := by
  rw [mulWeightGroupL1_biInvariantProjWeightedL1]
  exact biInvariantProjL1_mem K _

theorem biInvariantProjWeightedL1_eq_self {K : Subgroup G} [CompactSpace K]
    {f : WeightedL1 μ ω} (hf : mulWeightGroupL1 μ ω f ∈ biInvariantSubalgebra μ K) :
    biInvariantProjWeightedL1 K f = f := by
  apply (mulWeightGroupL1 μ ω).injective
  rw [mulWeightGroupL1_biInvariantProjWeightedL1]
  exact biInvariantProjL1_eq_self K hf

@[simp]
theorem biInvariantProjWeightedL1_comp_self (K : Subgroup G) [CompactSpace K]
    (f : WeightedL1 μ ω) :
    biInvariantProjWeightedL1 (μ := μ) (ω := ω) K (biInvariantProjWeightedL1 K f) =
      biInvariantProjWeightedL1 K f :=
  biInvariantProjWeightedL1_eq_self (biInvariantProjWeightedL1_mem K f)

theorem biInvariantProjWeightedL1_ccToWeightedL1 (K : Subgroup G) [CompactSpace K]
    (hω : ω.IsBiInvariant K) (φ : C_c(G, ℂ)) :
    biInvariantProjWeightedL1 (μ := μ) (ω := ω) K (ccToWeightedL1 μ ω φ) =
      ccToWeightedL1 μ ω (biInvariantAverageCc K φ) := by
  apply (mulWeightGroupL1 μ ω).injective
  rw [mulWeightGroupL1_biInvariantProjWeightedL1, mulWeightGroupL1_ccToWeightedL1,
    biInvariantProjL1_ccToGroupL1, mulWeightGroupL1_ccToWeightedL1,
    mulWeightCc_biInvariantAverageCc hω]

theorem integral_mulWeight_biInvariantProjWeightedL1 (K : Subgroup G) [CompactSpace K]
    (hω : ω.IsBiInvariant K) (f : WeightedL1 μ ω) :
    ∫ x, mulWeight ω (biInvariantProjWeightedL1 K f) x ∂μ = ∫ x, mulWeight ω f x ∂μ := by
  have hI (g : WeightedL1 μ ω) :
      ∫ x, mulWeight ω g x ∂μ = ∫ x, (mulWeightLI μ ω g) x ∂μ :=
    integral_congr_ae (coeFn_mulWeightLI g).symm
  rw [hI, hI]
  have hcL : Continuous (fun g : WeightedL1 μ ω =>
      ∫ x, (mulWeightLI μ ω (biInvariantProjWeightedL1 K g)) x ∂μ) :=
    continuous_integral.comp
      ((mulWeightLI μ ω).continuous.comp (biInvariantProjWeightedL1 K).continuous)
  have hcR : Continuous (fun g : WeightedL1 μ ω => ∫ x, (mulWeightLI μ ω g) x ∂μ) :=
    continuous_integral.comp (mulWeightLI μ ω).continuous
  have heq : ∀ φ : C_c(G, ℂ),
      ∫ x, (mulWeightLI μ ω (biInvariantProjWeightedL1 K (ccToWeightedL1 μ ω φ))) x ∂μ =
        ∫ x, (mulWeightLI μ ω (ccToWeightedL1 μ ω φ)) x ∂μ := by
    intro φ
    rw [biInvariantProjWeightedL1_ccToWeightedL1 K hω φ, mulWeightLI_ccToWeightedL1,
      mulWeightLI_ccToWeightedL1]
    have h1 := (integrable_mulWeightCc (μ := μ) ω (biInvariantAverageCc K φ)).coeFn_toL1
    have h2 := (integrable_mulWeightCc (μ := μ) ω φ).coeFn_toL1
    calc ∫ x, ((integrable_mulWeightCc (μ := μ) ω (biInvariantAverageCc K φ)).toL1
          (mulWeightCc ω (biInvariantAverageCc K φ)) : G → ℂ) x ∂μ
        = ∫ x, (mulWeightCc ω (biInvariantAverageCc K φ) : G → ℂ) x ∂μ :=
          integral_congr_ae h1
      _ = ∫ x, (biInvariantAverageCc K (mulWeightCc ω φ) : G → ℂ) x ∂μ := by
          rw [mulWeightCc_biInvariantAverageCc hω]
      _ = ∫ x, (mulWeightCc ω φ : G → ℂ) x ∂μ :=
          integral_biInvariantAverageCc K (mulWeightCc ω φ)
      _ = ∫ x, ((integrable_mulWeightCc (μ := μ) ω φ).toL1 (mulWeightCc ω φ) : G → ℂ) x ∂μ :=
          (integral_congr_ae h2).symm
  exact congrArg (fun h => h f) <| (denseRange_ccToWeightedL1 (μ := μ) (ω := ω)).equalizer
    hcL hcR (funext fun φ => heq φ)

end BiInvariantProj

end Algebra

end WeightedL1

section AbelianWeightedL1

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}

/-- On an abelian locally compact group, convolution in `WeightedL1 μ ω` is commutative. -/
theorem WeightedL1.mul_comm_of_commGroup (f g : WeightedL1 μ ω) : f * g = g * f := by
  have hdense := WeightedL1.denseRange_ccToWeightedL1 (μ := μ) (ω := ω)
  have hcontL : Continuous (fun p : WeightedL1 μ ω × WeightedL1 μ ω => p.1 * p.2) :=
    continuous_mul
  have hcontR : Continuous (fun p : WeightedL1 μ ω × WeightedL1 μ ω => p.2 * p.1) :=
    continuous_snd.mul continuous_fst
  have heq : ∀ φ ψ : C_c(G, ℂ),
      WeightedL1.ccToWeightedL1 μ ω φ * WeightedL1.ccToWeightedL1 μ ω ψ =
        WeightedL1.ccToWeightedL1 μ ω ψ * WeightedL1.ccToWeightedL1 μ ω φ := by
    intro φ ψ
    rw [← WeightedL1.ccToWeightedL1_mul, ← WeightedL1.ccToWeightedL1_mul]
    congr 1; ext x
    rw [weightedConvCc_apply, weightedConvCc_apply, weightedConvFun_apply, weightedConvFun_apply]
    congr 1; rw [← integral_inv_eq_self _ μ, ← integral_mul_left_eq_self _ x⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have h1 : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by group
    have h2 : (y⁻¹ * x)⁻¹ * x = y := by simp [mul_comm]
    rw [h1, h2]; ring
  have hp : DenseRange (fun p : C_c(G, ℂ) × C_c(G, ℂ) =>
      (WeightedL1.ccToWeightedL1 μ ω p.1, WeightedL1.ccToWeightedL1 μ ω p.2)) :=
    hdense.prodMap hdense
  exact congrArg (fun h => h (f, g)) <| hp.equalizer hcontL hcontR
    (funext fun (p : C_c(G, ℂ) × C_c(G, ℂ)) => heq p.1 p.2)

theorem WeightedL1.weightedTranslateL1_mul_right_of_commGroup (s : G) (f g : WeightedL1 μ ω) :
    WeightedL1.weightedTranslateL1 μ ω s (f * g) =
      f * WeightedL1.weightedTranslateL1 μ ω s g := by
  rw [WeightedL1.mul_comm_of_commGroup f g, WeightedL1.weightedTranslateL1_mul_left,
    WeightedL1.mul_comm_of_commGroup]

end AbelianWeightedL1

/-! ### 2. Multipliers of $\mathcal{L}^1_\omega(G)$ (Definition 2.2 and Theorem 2.3) -/

section GroupMultipliers

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Definition 2.2 (Multiplier on `𝓛¹_ω(G)`)**: a map `T : WeightedL1 μ ω → WeightedL1 μ ω`
is a multiplier if it is `ℂ`-linear, bounded (`∃ C, ∀ f, ‖T f‖ ≤ C * ‖f‖`), and commutes with
the weighted translation `Γ_ω^s` for every `s ∈ G`. -/
def IsGroupMultiplier {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (T : WeightedL1 μ ω → WeightedL1 μ ω) : Prop :=
  IsLinearMap ℂ T ∧ (∃ C : ℝ, ∀ f : WeightedL1 μ ω, ‖T f‖ ≤ C * ‖f‖) ∧
    (∀ s : G, ∀ f : WeightedL1 μ ω,
      T (WeightedL1.weightedTranslateL1 μ ω s f) = WeightedL1.weightedTranslateL1 μ ω s (T f))

theorem isGroupMultiplier_def {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (T : WeightedL1 μ ω → WeightedL1 μ ω) :
    IsGroupMultiplier T = (IsLinearMap ℂ T ∧
      (∃ C : ℝ, ∀ f : WeightedL1 μ ω, ‖T f‖ ≤ C * ‖f‖) ∧
      (∀ s : G, ∀ f : WeightedL1 μ ω, T (WeightedL1.weightedTranslateL1 μ ω s f) =
        WeightedL1.weightedTranslateL1 μ ω s (T f))) := rfl

@[simp, grind =]
theorem isGroupMultiplier_iff {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    {T : WeightedL1 μ ω → WeightedL1 μ ω} :
    IsGroupMultiplier T ↔ IsLinearMap ℂ T ∧
      (∃ C : ℝ, ∀ f : WeightedL1 μ ω, ‖T f‖ ≤ C * ‖f‖) ∧
      (∀ s : G, ∀ f : WeightedL1 μ ω, T (WeightedL1.weightedTranslateL1 μ ω s f) =
        WeightedL1.weightedTranslateL1 μ ω s (T f)) := Iff.rfl

namespace IsGroupMultiplier

variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}

/-- Promote a multiplier satisfying `IsGroupMultiplier T` to a `ContinuousLinearMap`. -/
def toContinuousLinearMap {T : WeightedL1 μ ω → WeightedL1 μ ω}
    (hT : IsGroupMultiplier T) : WeightedL1 μ ω →L[ℂ] WeightedL1 μ ω :=
  LinearMap.mkContinuous (hT.1.mk' T) (Classical.choose hT.2.1) (Classical.choose_spec hT.2.1)

@[simp]
theorem toContinuousLinearMap_apply {T : WeightedL1 μ ω → WeightedL1 μ ω}
    (hT : IsGroupMultiplier T) (f : WeightedL1 μ ω) :
    hT.toContinuousLinearMap f = T f := rfl

theorem continuous {T : WeightedL1 μ ω → WeightedL1 μ ω} (hT : IsGroupMultiplier T) :
    Continuous T :=
  hT.toContinuousLinearMap.continuous

theorem map_add {T : WeightedL1 μ ω → WeightedL1 μ ω} (hT : IsGroupMultiplier T)
    (f g : WeightedL1 μ ω) : T (f + g) = T f + T g :=
  hT.1.map_add f g

theorem map_smul {T : WeightedL1 μ ω → WeightedL1 μ ω} (hT : IsGroupMultiplier T)
    (c : ℂ) (f : WeightedL1 μ ω) : T (c • f) = c • T f :=
  hT.1.map_smul c f

theorem commute_weightedTranslateL1 {T : WeightedL1 μ ω → WeightedL1 μ ω}
    (hT : IsGroupMultiplier T) (s : G) (f : WeightedL1 μ ω) :
    T (WeightedL1.weightedTranslateL1 μ ω s f) =
      WeightedL1.weightedTranslateL1 μ ω s (T f) :=
  hT.2.2 s f

end IsGroupMultiplier

/-- The Banach algebra `M(𝓛¹_ω(G))` of multipliers on `WeightedL1 μ ω`, bundled directly from
Definition 2.2 as continuous `ℂ`-linear operators commuting with all weighted translations
`Γ_ω^s`. -/
structure GroupMultiplier (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (ω : Weight G) where
  /-- Underlying bounded `ℂ`-linear operator. -/
  toContinuousLinearMap : WeightedL1 μ ω →L[ℂ] WeightedL1 μ ω
  /-- Commutation with weighted left translations `Γ_ω^s`. -/
  commute_weightedTranslateL1' : ∀ (s : G) (f : WeightedL1 μ ω),
    toContinuousLinearMap (WeightedL1.weightedTranslateL1 μ ω s f) =
      WeightedL1.weightedTranslateL1 μ ω s (toContinuousLinearMap f)

namespace GroupMultiplier

variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}

instance : FunLike (GroupMultiplier μ ω) (WeightedL1 μ ω) (WeightedL1 μ ω) where
  coe T := T.toContinuousLinearMap
  coe_injective T₁ T₂ h := by
    obtain ⟨L₁, _⟩ := T₁; obtain ⟨L₂, _⟩ := T₂
    congr 1; exact DFunLike.coe_injective h

@[ext]
theorem ext {T₁ T₂ : GroupMultiplier μ ω} (h : ∀ f, T₁ f = T₂ f) : T₁ = T₂ :=
  DFunLike.ext T₁ T₂ h

theorem commute_weightedTranslateL1 (T : GroupMultiplier μ ω) (s : G) (f : WeightedL1 μ ω) :
    T (WeightedL1.weightedTranslateL1 μ ω s f) =
      WeightedL1.weightedTranslateL1 μ ω s (T f) :=
  T.commute_weightedTranslateL1' s f

theorem isGroupMultiplier (T : GroupMultiplier μ ω) : IsGroupMultiplier T :=
  ⟨⟨fun f g => map_add T.toContinuousLinearMap f g,
    fun c f => map_smul T.toContinuousLinearMap c f⟩,
    ⟨‖T.toContinuousLinearMap‖, fun f => T.toContinuousLinearMap.le_opNorm f⟩,
    T.commute_weightedTranslateL1'⟩

/-- Construct a `GroupMultiplier μ ω` from any map satisfying `IsGroupMultiplier`. -/
def ofIsGroupMultiplier {T : WeightedL1 μ ω → WeightedL1 μ ω}
    (hT : IsGroupMultiplier T) : GroupMultiplier μ ω where
  toContinuousLinearMap := hT.toContinuousLinearMap
  commute_weightedTranslateL1' := hT.2.2

@[simp]
theorem ofIsGroupMultiplier_apply {T : WeightedL1 μ ω → WeightedL1 μ ω}
    (hT : IsGroupMultiplier T) (f : WeightedL1 μ ω) :
    ofIsGroupMultiplier hT f = T f := rfl

instance : Zero (GroupMultiplier μ ω) := ⟨⟨0, fun _ _ => by simp⟩⟩
instance : One (GroupMultiplier μ ω) :=
  ⟨⟨ContinuousLinearMap.id ℂ (WeightedL1 μ ω), fun _ _ => rfl⟩⟩
instance : Add (GroupMultiplier μ ω) :=
  ⟨fun T₁ T₂ => ⟨T₁.toContinuousLinearMap + T₂.toContinuousLinearMap, fun s f => by
    simp [T₁.commute_weightedTranslateL1', T₂.commute_weightedTranslateL1']⟩⟩
instance : Neg (GroupMultiplier μ ω) :=
  ⟨fun T => ⟨-T.toContinuousLinearMap, fun s f => by
    simp [T.commute_weightedTranslateL1']⟩⟩
instance : Sub (GroupMultiplier μ ω) :=
  ⟨fun T₁ T₂ => ⟨T₁.toContinuousLinearMap - T₂.toContinuousLinearMap, fun s f => by
    simp [T₁.commute_weightedTranslateL1', T₂.commute_weightedTranslateL1']⟩⟩
instance : SMul ℂ (GroupMultiplier μ ω) :=
  ⟨fun c T => ⟨c • T.toContinuousLinearMap, fun s f => by
    simp [T.commute_weightedTranslateL1']⟩⟩
instance : Mul (GroupMultiplier μ ω) :=
  ⟨fun T₁ T₂ => ⟨T₁.toContinuousLinearMap.comp T₂.toContinuousLinearMap, fun s f => by
    simp [T₁.commute_weightedTranslateL1', T₂.commute_weightedTranslateL1']⟩⟩

@[simp] theorem zero_apply (f : WeightedL1 μ ω) : (0 : GroupMultiplier μ ω) f = 0 := rfl
@[simp] theorem one_apply (f : WeightedL1 μ ω) : (1 : GroupMultiplier μ ω) f = f := rfl
@[simp] theorem add_apply (T₁ T₂ : GroupMultiplier μ ω) (f : WeightedL1 μ ω) :
    (T₁ + T₂) f = T₁ f + T₂ f := rfl
@[simp] theorem neg_apply (T : GroupMultiplier μ ω) (f : WeightedL1 μ ω) : (-T) f = -T f := rfl
@[simp] theorem sub_apply (T₁ T₂ : GroupMultiplier μ ω) (f : WeightedL1 μ ω) :
    (T₁ - T₂) f = T₁ f - T₂ f := rfl
@[simp] theorem smul_apply (c : ℂ) (T : GroupMultiplier μ ω) (f : WeightedL1 μ ω) :
    (c • T) f = c • T f := rfl
@[simp] theorem mul_apply (T₁ T₂ : GroupMultiplier μ ω) (f : WeightedL1 μ ω) :
    (T₁ * T₂) f = T₁ (T₂ f) := rfl

instance : AddCommGroup (GroupMultiplier μ ω) where
  add_assoc a b c := ext fun f => add_assoc (a f) (b f) (c f)
  zero_add a := ext fun f => zero_add (a f)
  add_zero a := ext fun f => add_zero (a f)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := ext fun f => sub_eq_add_neg (a f) (b f)
  neg_add_cancel a := ext fun f => neg_add_cancel (a f)
  add_comm a b := ext fun f => add_comm (a f) (b f)

instance : Ring (GroupMultiplier μ ω) where
  __ : AddCommGroup (GroupMultiplier μ ω) := inferInstance
  left_distrib a b c := ext fun f => map_add a.toContinuousLinearMap (b f) (c f)
  right_distrib a b c := ext fun f => rfl
  zero_mul a := ext fun f => rfl
  mul_zero a := ext fun f => map_zero a.toContinuousLinearMap
  mul_assoc a b c := ext fun f => rfl
  one_mul a := ext fun f => rfl
  mul_one a := ext fun f => rfl
  npow := npowRec

instance : Module ℂ (GroupMultiplier μ ω) where
  one_smul a := ext fun f => one_smul ℂ (a f)
  mul_smul c₁ c₂ a := ext fun f => mul_smul c₁ c₂ (a f)
  smul_zero c := ext fun _ => smul_zero c
  smul_add c a b := ext fun f => smul_add c (a f) (b f)
  add_smul c₁ c₂ a := ext fun f => add_smul c₁ c₂ (a f)
  zero_smul a := ext fun f => zero_smul ℂ (a f)

/-- Normed ring structure induced from the operator norm on
`WeightedL1 μ ω →L[ℂ] WeightedL1 μ ω`. -/
instance : NormedRing (GroupMultiplier μ ω) :=
  NormedRing.induced (GroupMultiplier μ ω) (WeightedL1 μ ω →L[ℂ] WeightedL1 μ ω)
    ({ toFun := GroupMultiplier.toContinuousLinearMap
       map_one' := rfl, map_mul' := fun _ _ => rfl,
       map_zero' := rfl, map_add' := fun _ _ => rfl } :
      GroupMultiplier μ ω →+* (WeightedL1 μ ω →L[ℂ] WeightedL1 μ ω))
    fun T₁ T₂ h => by cases T₁; cases T₂; congr

theorem norm_def (T : GroupMultiplier μ ω) : ‖T‖ = ‖T.toContinuousLinearMap‖ := rfl

end GroupMultiplier

end GroupMultipliers

section AbelianMultiplierTheorem

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}

private lemma mul_eq_integral_weightedTranslateL1 (g h : WeightedL1 μ ω) :
    g * h = ∫ s : G, (WeightedL1.mulWeightLI μ ω g) s •
      WeightedL1.weightedTranslateL1 μ ω s h ∂μ := by
  let u := WeightedL1.mulWeightLI μ ω g
  let v := WeightedL1.mulWeightLI μ ω h
  have hint : Integrable (fun s : G => u s • Lp.leftTranslation μ 1 ℂ s v) μ :=
    Lp.integrable_smul_leftTranslation ENNReal.one_ne_top (L1.integrable_coeFn u) v
  rw [WeightedL1.mul_def, Lp.convolutionL_apply]
  change (WeightedL1.mulWeightLI μ ω).symm.toLinearIsometry.toContinuousLinearMap
      (∫ s : G, u s • Lp.leftTranslation μ 1 ℂ s v ∂μ) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (.of_forall fun s => ?_)
  change (WeightedL1.mulWeightLI μ ω).symm (u s • Lp.leftTranslation μ 1 ℂ s v) = _
  rw [map_smul]; rfl

/-- **Theorem 2.3 (Characterization of multipliers on abelian weighted group algebras)**:
for a locally compact abelian group `G` and a `ℂ`-linear map
`T : WeightedL1 μ ω → WeightedL1 μ ω`, `T` is a multiplier in the sense of Definition 2.2
(`IsGroupMultiplier T`) if and only if `T (f * g) = T f * g` and `T (f * g) = f * T g` for all
`f, g ∈ WeightedL1 μ ω`. -/
theorem isGroupMultiplier_iff_forall_mul_eq (T : WeightedL1 μ ω → WeightedL1 μ ω)
    (hTlin : IsLinearMap ℂ T) :
    IsGroupMultiplier T ↔
      ∀ f g : WeightedL1 μ ω, T (f * g) = T f * g ∧ T (f * g) = f * T g := by
  constructor
  · intro hT f g
    let Tclm := hT.toContinuousLinearMap
    have hmul (x y : WeightedL1 μ ω) : T (y * x) = y * T x := by
      let u := WeightedL1.mulWeightLI μ ω y
      let v := WeightedL1.mulWeightLI μ ω x
      have hint : Integrable (fun s : G => u s • Lp.leftTranslation μ 1 ℂ s v) μ :=
        Lp.integrable_smul_leftTranslation ENNReal.one_ne_top (L1.integrable_coeFn u) v
      have hint_w : Integrable (fun s : G => u s • WeightedL1.weightedTranslateL1 μ ω s x) μ := by
        have h_eq : (fun s : G => u s • WeightedL1.weightedTranslateL1 μ ω s x) =
            (WeightedL1.mulWeightLI μ ω).symm ∘
              (fun s : G => u s • Lp.leftTranslation μ 1 ℂ s v) := by
          ext1 s; change _ = (WeightedL1.mulWeightLI μ ω).symm (u s • _)
          rw [map_smul]; rfl
        rw [h_eq]
        exact ((WeightedL1.mulWeightLI μ ω).symm.toLinearIsometry.toContinuousLinearMap
          ).integrable_comp hint
      change Tclm (y * x) = _
      rw [mul_eq_integral_weightedTranslateL1 y x]
      change Tclm (∫ s : G, u s • WeightedL1.weightedTranslateL1 μ ω s x ∂μ) = _
      rw [← Tclm.integral_comp_comm hint_w]
      have hmap (s : G) :
          Tclm (u s • WeightedL1.weightedTranslateL1 μ ω s x) =
            u s • WeightedL1.weightedTranslateL1 μ ω s (T x) := by
        rw [map_smul]; exact congrArg (u s • ·) (hT.commute_weightedTranslateL1 s x)
      change ∫ s : G, Tclm (u s • WeightedL1.weightedTranslateL1 μ ω s x) ∂μ = _
      simp_rw [hmap]
      exact (mul_eq_integral_weightedTranslateL1 y (T x)).symm
    exact ⟨by rw [WeightedL1.mul_comm_of_commGroup f g, hmul f g,
      WeightedL1.mul_comm_of_commGroup], hmul g f⟩
  · intro hmul
    refine ⟨hTlin, ?_, fun s f => ?_⟩
    · let dc : DoubleCentralizer ℂ (WeightedL1 μ ω) :=
        DoubleCentralizer.ofCentral ℂ T T fun f g => (hmul f g).1.symm.trans (hmul f g).2
      have hbd (f : WeightedL1 μ ω) : ‖T f‖ ≤ ‖dc.fst‖ * ‖f‖ := by
        simpa [dc] using dc.fst.le_opNorm f
      exact ⟨‖dc.fst‖, hbd⟩
    · refine FaithfulSMul.eq_of_smul_eq_smul
        (M := WeightedL1 μ ω) (α := WeightedL1 μ ω) fun g => ?_
      rw [smul_eq_mul, smul_eq_mul]
      calc T (WeightedL1.weightedTranslateL1 μ ω s f) * g
          = T (WeightedL1.weightedTranslateL1 μ ω s f * g) := (hmul _ _).1.symm
        _ = T (WeightedL1.weightedTranslateL1 μ ω s (f * g)) := by
            rw [WeightedL1.weightedTranslateL1_mul_left]
        _ = T (f * WeightedL1.weightedTranslateL1 μ ω s g) := by
            rw [WeightedL1.weightedTranslateL1_mul_right_of_commGroup]
        _ = T f * WeightedL1.weightedTranslateL1 μ ω s g := (hmul _ _).1
        _ = WeightedL1.weightedTranslateL1 μ ω s g * T f :=
            WeightedL1.mul_comm_of_commGroup _ _
        _ = WeightedL1.weightedTranslateL1 μ ω s (g * T f) :=
            (WeightedL1.weightedTranslateL1_mul_left s g (T f)).symm
        _ = WeightedL1.weightedTranslateL1 μ ω s (T f * g) := by
            rw [WeightedL1.mul_comm_of_commGroup]
        _ = WeightedL1.weightedTranslateL1 μ ω s (T f) * g :=
            WeightedL1.weightedTranslateL1_mul_left s (T f) g

theorem GroupMultiplier.map_mul_left (T : GroupMultiplier μ ω) (f g : WeightedL1 μ ω) :
    T (f * g) = T f * g :=
  ((isGroupMultiplier_iff_forall_mul_eq T
    ⟨fun x y => map_add T.toContinuousLinearMap x y,
     fun c x => map_smul T.toContinuousLinearMap c x⟩).mp T.isGroupMultiplier f g).1

theorem GroupMultiplier.map_mul_right (T : GroupMultiplier μ ω) (f g : WeightedL1 μ ω) :
    T (f * g) = f * T g :=
  ((isGroupMultiplier_iff_forall_mul_eq T
    ⟨fun x y => map_add T.toContinuousLinearMap x y,
     fun c x => map_smul T.toContinuousLinearMap c x⟩).mp T.isGroupMultiplier f g).2

/-- Multiplication in `GroupMultiplier μ ω` is commutative on abelian `G`. -/
theorem groupMultiplier_mul_comm (T₁ T₂ : GroupMultiplier μ ω) : T₁ * T₂ = T₂ * T₁ := by
  apply GroupMultiplier.ext; intro f
  refine FaithfulSMul.eq_of_smul_eq_smul
    (M := WeightedL1 μ ω) (α := WeightedL1 μ ω) fun g => ?_
  rw [smul_eq_mul, smul_eq_mul, GroupMultiplier.mul_apply, GroupMultiplier.mul_apply]
  calc T₁ (T₂ f) * g = T₁ (T₂ f * g) := (T₁.map_mul_left (T₂ f) g).symm
    _ = T₁ (T₂ (f * g)) := by rw [T₂.map_mul_left]
    _ = T₁ (f * T₂ g) := by rw [T₂.map_mul_right]
    _ = T₁ f * T₂ g := T₁.map_mul_left f (T₂ g)
    _ = T₂ (T₁ f * g) := (T₂.map_mul_right (T₁ f) g).symm
    _ = T₂ (T₁ f) * g := T₂.map_mul_left (T₁ f) g

end AbelianMultiplierTheorem

end Papers.arxiv_2406_03613
