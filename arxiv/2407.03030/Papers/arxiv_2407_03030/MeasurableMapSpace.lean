module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "An isometric extensor of
   metrics", arXiv:2407.03030, https://arxiv.org/abs/2407.03030. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CompatibleMetric.ContinuousPseudometric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Topology.Metrizable.Bing
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.MeasureTheory.Constructions.Polish.Perfect
import TauCeti.MeasureTheory.Function.Lusin
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Spaces of Measurable Functions, Lusin Topology Invariance, and the Dyadic Sequence Model

This module formalizes spaces of Borel measurable maps $\mathcal{C}(Z, \mathfrak{C})$ equipped with
their $L^1$-type integral metrics, proves their isometric metric-extension properties and Lusin-type
topology independence over Polish probability spaces, and specializes the construction to the dyadic
probability measure $\Psi = \sum_{s \in \mathbb{N}} 2^{-(s+1)} \delta_s$ on $\mathbb{N}$.

As in standard $L^1$ spaces on probability spaces $(Q, \mu)$, the extended integral functional
$\int_Q d(f(t), g(t))\,d\mu(t)$ is formalized both on genuine Borel functions (`BorelMap`,
`BorelMapSpace`) and on the $\mu$-almost everywhere quotient (`MeasurableMapQuot`,
`MeasurableMapSpace`) where vanishing integral distance characterizes equality. When $(Q, \mu)$ is
$\mathbb{N}$ with the strictly positive measure `dyadicProbMeasure`, $\mu$-a.e. equality coincides
with pointwise equality, yielding a canonical homeomorphism and compatible-metric transport with
`DyadicSeqSpace`.

## Main declarations

- `Papers.arxiv_2407_03030.BorelMap`, `Papers.arxiv_2407_03030.borelMapEDist`,
  `Papers.arxiv_2407_03030.MeasurableMapQuot`, `Papers.arxiv_2407_03030.measurableMapEDist`,
  `Papers.arxiv_2407_03030.MeasurableMapSpace`, `Papers.arxiv_2407_03030.BorelMapSpace`,
  `Papers.arxiv_2407_03030.measurableMapEmb`, `Papers.arxiv_2407_03030.measurableMapDist`.
- `Papers.arxiv_2407_03030.measurableMapDist_emb`,
  `Papers.arxiv_2407_03030.measurableMapEDist_lt_top`,
  `Papers.arxiv_2407_03030.iSup_edist_measurableMapDist`: isometric constant embedding,
  integrable finiteness, and supremum-distance preservation over Borel probability spaces.
- `Papers.arxiv_2407_03030.exists_pos_forall_lt_of_isCompact_continuous`: uniform metric-ball
  comparison along continuous maps on compact spaces.
- `Papers.arxiv_2407_03030.aestronglyMeasurable_of_measurable_borel`: Bogachev's separability
  theorem for Borel measurable maps from Polish spaces into metrizable spaces under standard Lean
  axioms.
- `Papers.arxiv_2407_03030.measurableMapMetricSpace_eq_topologicalSpace`,
  `Papers.arxiv_2407_03030.measurableMapCompatibleMetric`,
  `Papers.arxiv_2407_03030.isEmbedding_measurableMapEmb`,
  `Papers.arxiv_2407_03030.edist_measurableMapCompatibleMetric`,
  `Papers.arxiv_2407_03030.isometry_measurableMapCompatibleMetric`: Lusin topology independence
  and compatible-metric structure over Polish probability spaces.
- `Papers.arxiv_2407_03030.dyadicProbMeasure`, `Papers.arxiv_2407_03030.DyadicSeqSpace`,
  `Papers.arxiv_2407_03030.dyadicSeqEmb`, `Papers.arxiv_2407_03030.dyadicSeqDist`,
  `Papers.arxiv_2407_03030.dyadicSeqHomeomorphMeasurableMapSpace`,
  `Papers.arxiv_2407_03030.dyadicSeqCompatibleMetric`.

## Source correspondence

- Source preprint: Yoshito Ishiki, *An isometric extensor of metrics*, `arXiv:2407.03030v1`,
  Subsection 2.4.3:
  - Proposition 2.13: `measurableMapDist_emb`,
    `measurableMapEDist_lt_top`, and `iSup_edist_measurableMapDist` /
    `edist_measurableMapCompatibleMetric`.
  - Lemma 2.14: `exists_pos_forall_lt_of_isCompact_continuous`.
  - Proposition 2.15: `aestronglyMeasurable_of_measurable_borel`,
    `measurableMapMetricSpace_eq_topologicalSpace`, and `measurableMapCompatibleMetric`.
  - Dyadic specialization `(ℕ, Ψ)`: `dyadicProbMeasure`, `DyadicSeqSpace`,
    `dyadicSeqHomeomorphMeasurableMapSpace`, and `dyadicSeqCompatibleMetric`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.TopologicalSpace Set TopologicalSpace Topology
open scoped Cardinal ENNReal

namespace Papers.arxiv_2407_03030

/-! ### 1. Borel maps, $\mu$-a.e. quotients, and integrable measurable map spaces -/

/-- A Borel measurable map `f : Q → Z` from a Borel space `Q` into a topological space `Z`
(equipped on the codomain with `borel Z`). -/
@[ext]
structure BorelMap (Q Z : Type*) [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [TopologicalSpace Z] where
  /-- Underlying function `Q → Z`. -/
  toFun : Q → Z
  /-- Borel measurability with respect to `borel Z` on the target space. -/
  measurable_toFun : @Measurable Q Z ‹_› (borel Z) toFun

namespace BorelMap

variable {Q Z : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [TopologicalSpace Z]

instance instCoeFun : CoeFun (BorelMap Q Z) (fun _ ↦ Q → Z) where coe := BorelMap.toFun

/-- Pointwise evaluation of `BorelMap.mk`. -/
@[simp]
lemma coe_mk (f : Q → Z) (hf : @Measurable Q Z ‹_› (borel Z) f) (t : Q) :
    (⟨f, hf⟩ : BorelMap Q Z) t = f t := rfl

/-- Pointwise extensionality for `BorelMap Q Z`. -/
lemma ext_apply {f g : BorelMap Q Z} (h : ∀ t, f t = g t) : f = g := BorelMap.ext (funext h)

/-- Construct a `BorelMap Q Z` from any continuous map `f : Q → Z`. -/
def ofContinuous {f : Q → Z} (hf : Continuous f) : BorelMap Q Z where
  toFun := f
  measurable_toFun := by
    let _ : MeasurableSpace Z := borel Z; have : BorelSpace Z := ⟨rfl⟩; exact hf.measurable

/-- Pointwise evaluation of `BorelMap.ofContinuous`. -/
@[simp, grind =]
lemma ofContinuous_apply {f : Q → Z} (hf : Continuous f) (t : Q) : ofContinuous hf t = f t := rfl

variable (Q) in
/-- Constant Borel map sending every point of `Q` to `z : Z`. -/
def const (z : Z) : BorelMap Q Z := ofContinuous (continuous_const (y := z))

/-- Pointwise evaluation of `BorelMap.const`. -/
@[simp, grind =]
lemma const_apply (z : Z) (t : Q) : const Q z t = z := rfl

private lemma measurable_ofReal_dist_right (f : BorelMap Q Z) (d : CompatibleMetric Z) (a : Z) :
    Measurable (fun t : Q ↦ ENNReal.ofReal (d (f t) a)) := by
  let _ : MetricSpace Z := d.toMetricSpace
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  exact (ENNReal.continuous_ofReal.comp
    (continuous_dist.comp (continuous_id.prodMk continuous_const))).measurable.comp
    f.measurable_toFun

end BorelMap

section CarrierDefs

variable (Q : Type*) [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q)
  (Z : Type*) [TopologicalSpace Z]

/-- Setoid of `μ`-almost everywhere equality on `BorelMap Q Z`. -/
def borelMapAESetoid : Setoid (BorelMap Q Z) where
  r f g := (f : Q → Z) =ᵐ[μ] (g : Q → Z)
  iseqv := ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Quotient of `BorelMap Q Z` by `μ`-almost everywhere equality. -/
def MeasurableMapQuot : Type _ := Quotient (borelMapAESetoid Q μ Z)

end CarrierDefs

section CarrierAndEDist

variable {Q Z : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [TopologicalSpace Z]

/-- Extended $L^1$ integral distance $\int_Q d(f(t), g(t))\,d\mu(t)$ in `ℝ≥0∞` on `BorelMap Q Z`. -/
noncomputable def borelMapEDist (μ : Measure Q) (d : CompatibleMetric Z)
    (f g : BorelMap Q Z) : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (d (f t) (g t)) ∂μ

/-- Definitional unfolding of `borelMapEDist`. -/
lemma borelMapEDist_def (μ : Measure Q) (d : CompatibleMetric Z) (f g : BorelMap Q Z) :
    borelMapEDist μ d f g = ∫⁻ t, ENNReal.ofReal (d (f t) (g t)) ∂μ := rfl

/-- Self-distance vanishes for `borelMapEDist`. -/
@[simp, grind =]
lemma borelMapEDist_self (μ : Measure Q) (d : CompatibleMetric Z) (f : BorelMap Q Z) :
    borelMapEDist μ d f f = 0 := by simp [borelMapEDist]

/-- Symmetry of `borelMapEDist`. -/
lemma borelMapEDist_comm (μ : Measure Q) (d : CompatibleMetric Z) (f g : BorelMap Q Z) :
    borelMapEDist μ d f g = borelMapEDist μ d g f := by simp only [borelMapEDist, d.dist_comm]

/-- `borelMapEDist` respects `μ`-almost everywhere equality of Borel maps. -/
theorem borelMapEDist_congr_ae {μ : Measure Q} {d : CompatibleMetric Z}
    {f f' g g' : BorelMap Q Z} (hf : (f : Q → Z) =ᵐ[μ] (f' : Q → Z))
    (hg : (g : Q → Z) =ᵐ[μ] (g' : Q → Z)) :
    borelMapEDist μ d f g = borelMapEDist μ d f' g' := by
  refine lintegral_congr_ae ?_; filter_upwards [hf, hg] with t hft hgt; rw [hft, hgt]

/-- Extended distance between constant Borel maps on a probability space. -/
@[simp]
theorem borelMapEDist_const (μ : Measure Q) [IsProbabilityMeasure μ] (d : CompatibleMetric Z)
    (x y : Z) :
    borelMapEDist μ d (BorelMap.const Q x) (BorelMap.const Q y) = ENNReal.ofReal (d x y) := by
  simp [borelMapEDist]

private lemma lintegral_le_lintegral_add_const {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {h₁ h₂ : α → ℝ≥0∞} {c : ℝ≥0∞} (hle : ∀ t, h₁ t ≤ h₂ t + c) :
    (∫⁻ t, h₁ t ∂μ) ≤ (∫⁻ t, h₂ t ∂μ) + c := by
  calc
    (∫⁻ t, h₁ t ∂μ) ≤ ∫⁻ t, h₂ t + c ∂μ := lintegral_mono hle
    _ = (∫⁻ t, h₂ t ∂μ) + ∫⁻ _, c ∂μ := lintegral_add_right h₂ measurable_const
    _ = (∫⁻ t, h₂ t ∂μ) + c := by simp

private lemma borelMapEDist_const_lt_top_transfer {μ : Measure Q} [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {w d : CompatibleMetric Z} (hw : w ∈ ℭ) (hd : d ∈ ℭ)
    {f : BorelMap Q Z} {a b : Z} (hfin : borelMapEDist μ w f (BorelMap.const Q a) < ⊤) :
    borelMapEDist μ d f (BorelMap.const Q b) < ⊤ := by
  have hdw : edist d w < ⊤ := CompatibleMetric.FiniteDistClass.edist_lt_top hd hw
  let C : ℝ := (edist d w).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hbound : ∀ x y : Z, |d x y - w x y| ≤ C :=
    (CompatibleMetric.edist_le_ofReal_iff hC0).mp (by rw [ENNReal.ofReal_toReal hdw.ne])
  have hpt : ∀ t : Q, ENNReal.ofReal (d (f t) b) ≤
      ENNReal.ofReal (w (f t) a) + ENNReal.ofReal (w a b + C) := fun t ↦ by
    have h1 : d (f t) b ≤ w (f t) a + (w a b + C) := by
      linarith [(abs_le.mp (hbound (f t) b)).2, w.dist_triangle (f t) a b]
    exact (ENNReal.ofReal_le_ofReal h1).trans_eq
      (ENNReal.ofReal_add (w.dist_nonneg (f t) a) (add_nonneg (w.dist_nonneg a b) hC0))
  have hle : borelMapEDist μ d f (BorelMap.const Q b) ≤
      borelMapEDist μ w f (BorelMap.const Q a) + ENNReal.ofReal (w a b + C) :=
    lintegral_le_lintegral_add_const μ hpt
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.ofReal_lt_top⟩)

/-- Canonical quotient projection from `BorelMap Q Z` to `MeasurableMapQuot Q μ Z`. -/
def MeasurableMapQuot.mk (μ : Measure Q) (f : BorelMap Q Z) : MeasurableMapQuot Q μ Z :=
  Quotient.mk (borelMapAESetoid Q μ Z) f

/-- Equality in `MeasurableMapQuot Q μ Z` holds iff the representatives agree `μ`-a.e. -/
@[simp, grind =]
lemma MeasurableMapQuot.mk_eq_mk_iff {μ : Measure Q} {f g : BorelMap Q Z} :
    MeasurableMapQuot.mk μ f = MeasurableMapQuot.mk μ g ↔ (f : Q → Z) =ᵐ[μ] (g : Q → Z) :=
  Quotient.eq

variable (Q) in
/-- Constant `μ`-a.e. equivalence class in `MeasurableMapQuot Q μ Z`. -/
def measurableMapQuotConst (μ : Measure Q) (z : Z) : MeasurableMapQuot Q μ Z :=
  MeasurableMapQuot.mk μ (BorelMap.const Q z)

/-- Definitional unfolding of `measurableMapQuotConst`. -/
lemma measurableMapQuotConst_def (μ : Measure Q) (z : Z) :
    measurableMapQuotConst Q μ z = MeasurableMapQuot.mk μ (BorelMap.const Q z) := rfl

/-- Extended $L^1$ distance descended to `MeasurableMapQuot Q μ Z`. -/
noncomputable def measurableMapEDist (μ : Measure Q) (d : CompatibleMetric Z) :
    MeasurableMapQuot Q μ Z → MeasurableMapQuot Q μ Z → ℝ≥0∞ :=
  Quotient.lift₂ (borelMapEDist μ d) fun _ _ _ _ hf hg ↦ borelMapEDist_congr_ae hf hg

/-- Evaluation of `measurableMapEDist` on quotient representatives. -/
@[simp, grind =]
lemma measurableMapEDist_mk (μ : Measure Q) (d : CompatibleMetric Z) (f g : BorelMap Q Z) :
    measurableMapEDist μ d (MeasurableMapQuot.mk μ f) (MeasurableMapQuot.mk μ g) =
      borelMapEDist μ d f g := rfl

/-- Self-distance vanishes for `measurableMapEDist`. -/
@[simp, grind =]
lemma measurableMapEDist_self (μ : Measure Q) (d : CompatibleMetric Z)
    (f : MeasurableMapQuot Q μ Z) : measurableMapEDist μ d f f = 0 :=
  Quotient.inductionOn f fun f₀ ↦ borelMapEDist_self μ d f₀

/-- Symmetry of `measurableMapEDist`. -/
lemma measurableMapEDist_comm (μ : Measure Q) (d : CompatibleMetric Z)
    (f g : MeasurableMapQuot Q μ Z) : measurableMapEDist μ d f g = measurableMapEDist μ d g f :=
  Quotient.inductionOn₂ f g fun f₀ g₀ ↦ borelMapEDist_comm μ d f₀ g₀

/-- Extended distance between constant classes in `MeasurableMapQuot Q μ Z`. -/
@[simp]
theorem measurableMapEDist_const (μ : Measure Q) [IsProbabilityMeasure μ] (d : CompatibleMetric Z)
    (x y : Z) :
    measurableMapEDist μ d (measurableMapQuotConst Q μ x) (measurableMapQuotConst Q μ y) =
      ENNReal.ofReal (d x y) := borelMapEDist_const μ d x y

end CarrierAndEDist

section SpaceDefs

variable (Q : Type*) [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q)
  (Z : Type*) [TopologicalSpace Z] (ℭ : CompatibleMetric.FiniteDistClass Z)

/-- Unquotiented integrable Borel map space consisting of Borel maps at finite integral distance
from constant maps for `ℭ`. -/
def BorelMapSpace : Type _ :=
  {f : BorelMap Q Z //
    ∀ d ∈ (ℭ : Set (CompatibleMetric Z)), ∀ a : Z, borelMapEDist μ d f (BorelMap.const Q a) < ⊤}

/-- Space $\mathcal{C}(Z, \mathfrak{C})$ of `μ`-a.e. equivalence classes of Borel maps `Q → Z` at
finite $L^1$ distance from constant maps for metrics in `ℭ`. -/
def MeasurableMapSpace : Type _ :=
  {f : MeasurableMapQuot Q μ Z //
    ∀ d ∈ (ℭ : Set (CompatibleMetric Z)), ∀ a : Z,
      measurableMapEDist μ d f (measurableMapQuotConst Q μ a) < ⊤}

end SpaceDefs

section SpaceAPI

variable {Q Z : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [TopologicalSpace Z]

/-- Single-basepoint, single-metric characterization of integrability for `MeasurableMapSpace`. -/
theorem mem_measurableMapSpace_iff_single {μ : Measure Q} [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {w : CompatibleMetric Z} (hw : w ∈ ℭ) (a : Z)
    {f : MeasurableMapQuot Q μ Z} :
    (∀ d ∈ (ℭ : Set (CompatibleMetric Z)), ∀ b : Z,
      measurableMapEDist μ d f (measurableMapQuotConst Q μ b) < ⊤) ↔
      measurableMapEDist μ w f (measurableMapQuotConst Q μ a) < ⊤ := by
  refine ⟨fun h ↦ h w hw a, fun h d hd b ↦ ?_⟩
  induction f using Quotient.inductionOn with
  | h f₀ => exact borelMapEDist_const_lt_top_transfer hw hd h

/-- Existential characterization of integrability for `MeasurableMapSpace` when `Z` is nonempty. -/
theorem mem_measurableMapSpace_iff_exists {μ : Measure Q} [IsProbabilityMeasure μ] [Nonempty Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {f : MeasurableMapQuot Q μ Z} :
    (∀ d ∈ (ℭ : Set (CompatibleMetric Z)), ∀ a : Z,
      measurableMapEDist μ d f (measurableMapQuotConst Q μ a) < ⊤) ↔
      ∃ d ∈ (ℭ : Set (CompatibleMetric Z)), ∃ a : Z,
        measurableMapEDist μ d f (measurableMapQuotConst Q μ a) < ⊤ := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, a, hfin⟩ ↦ (mem_measurableMapSpace_iff_single hw a).mpr hfin⟩
  obtain ⟨w, hw⟩ := ℭ.nonempty; obtain ⟨a⟩ := ‹Nonempty Z›; exact ⟨w, hw, a, h w hw a⟩

variable (Q) in
/-- Constant-map embedding $I_Z \colon Z \to \text{`BorelMapSpace Q μ Z ℭ`}$. -/
def borelMapEmb (μ : Measure Q) [IsProbabilityMeasure μ]
    (ℭ : CompatibleMetric.FiniteDistClass Z) (z : Z) : BorelMapSpace Q μ Z ℭ :=
  ⟨BorelMap.const Q z, fun d _ a ↦ by simp [borelMapEDist_const]⟩

variable (Q) in
/-- Constant-map embedding $I_Z \colon Z \to \mathcal{C}(Z, \mathfrak{C})$. -/
def measurableMapEmb (μ : Measure Q) [IsProbabilityMeasure μ]
    (ℭ : CompatibleMetric.FiniteDistClass Z) (z : Z) : MeasurableMapSpace Q μ Z ℭ :=
  ⟨measurableMapQuotConst Q μ z, fun d _ a ↦ by simp [measurableMapEDist_const]⟩

/-- Underlying `MeasurableMapQuot` class of `measurableMapEmb`. -/
@[simp, grind =]
lemma measurableMapEmb_coe (μ : Measure Q) [IsProbabilityMeasure μ]
    (ℭ : CompatibleMetric.FiniteDistClass Z) (z : Z) :
    (measurableMapEmb Q μ ℭ z).1 = measurableMapQuotConst Q μ z := rfl

/-- Real-valued $L^1$ pseudometric on `BorelMapSpace Q μ Z ℭ`. -/
noncomputable def borelMapDist (μ : Measure Q) {ℭ : CompatibleMetric.FiniteDistClass Z}
    (d : CompatibleMetric Z) (f g : BorelMapSpace Q μ Z ℭ) : ℝ :=
  (borelMapEDist μ d f.1 g.1).toReal

/-- Real-valued $L^1$ distance $\mathcal{C}(d)(f, g)$ on `MeasurableMapSpace Q μ Z ℭ`. -/
noncomputable def measurableMapDist (μ : Measure Q) {ℭ : CompatibleMetric.FiniteDistClass Z}
    (d : CompatibleMetric Z) (f g : MeasurableMapSpace Q μ Z ℭ) : ℝ :=
  (measurableMapEDist μ d f.1 g.1).toReal

/-- Definitional unfolding of `measurableMapDist`. -/
lemma measurableMapDist_def (μ : Measure Q) {ℭ : CompatibleMetric.FiniteDistClass Z}
    (d : CompatibleMetric Z) (f g : MeasurableMapSpace Q μ Z ℭ) :
    measurableMapDist μ d f g = (measurableMapEDist μ d f.1 g.1).toReal := rfl

/-- Self-distance vanishes for `measurableMapDist`. -/
@[simp, grind =]
lemma measurableMapDist_self (μ : Measure Q) {ℭ : CompatibleMetric.FiniteDistClass Z}
    (d : CompatibleMetric Z) (f : MeasurableMapSpace Q μ Z ℭ) :
    measurableMapDist μ d f f = 0 := by simp [measurableMapDist]

/-- Symmetry of `measurableMapDist`. -/
lemma measurableMapDist_comm (μ : Measure Q) {ℭ : CompatibleMetric.FiniteDistClass Z}
    (d : CompatibleMetric Z) (f g : MeasurableMapSpace Q μ Z ℭ) :
    measurableMapDist μ d f g = measurableMapDist μ d g f := by
  simp only [measurableMapDist, measurableMapEDist_comm]

/-- Nonnegativity of `measurableMapDist`. -/
lemma measurableMapDist_nonneg (μ : Measure Q) {ℭ : CompatibleMetric.FiniteDistClass Z}
    (d : CompatibleMetric Z) (f g : MeasurableMapSpace Q μ Z ℭ) :
    0 ≤ measurableMapDist μ d f g := ENNReal.toReal_nonneg

end SpaceAPI

/-! ### 2. Isometric constant embedding, finiteness, and metric-space isometry -/

section BasicProperties

variable {Q Z : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [TopologicalSpace Z]

/-- Extended $L^1$ distance on `measurableMapEmb` recovers `ENNReal.ofReal (d x y)`. -/
theorem measurableMapEDist_emb (μ : Measure Q) [IsProbabilityMeasure μ]
    (ℭ : CompatibleMetric.FiniteDistClass Z) (d : CompatibleMetric Z) (x y : Z) :
    measurableMapEDist μ d (measurableMapEmb Q μ ℭ x).1 (measurableMapEmb Q μ ℭ y).1 =
      ENNReal.ofReal (d x y) := measurableMapEDist_const μ d x y

/-- Constant maps isometrically embed `(Z, d)` into `(MeasurableMapSpace Q μ Z ℭ, C(d))`. -/
@[simp]
theorem measurableMapDist_emb (μ : Measure Q) [IsProbabilityMeasure μ]
    (ℭ : CompatibleMetric.FiniteDistClass Z) (d : CompatibleMetric Z) (x y : Z) :
    measurableMapDist μ d (measurableMapEmb Q μ ℭ x) (measurableMapEmb Q μ ℭ y) = d x y := by
  rw [measurableMapDist, measurableMapEDist_emb, ENNReal.toReal_ofReal (d.dist_nonneg x y)]

/-- Constant maps isometrically embed `(Z, d)` into `(BorelMapSpace Q μ Z ℭ, C(d))`. -/
@[simp]
theorem borelMapDist_emb (μ : Measure Q) [IsProbabilityMeasure μ]
    (ℭ : CompatibleMetric.FiniteDistClass Z) (d : CompatibleMetric Z) (x y : Z) :
    borelMapDist μ d (borelMapEmb Q μ ℭ x) (borelMapEmb Q μ ℭ y) = d x y := by
  change (borelMapEDist μ d (BorelMap.const Q x) (BorelMap.const Q y)).toReal = d x y
  rw [borelMapEDist_const, ENNReal.toReal_ofReal (d.dist_nonneg x y)]

/-- Every pair in `BorelMapSpace Q μ Z ℭ` has finite extended $L^1$ distance for every `d ∈ ℭ`. -/
theorem borelMapEDist_lt_top (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (f g : BorelMapSpace Q μ Z ℭ) : borelMapEDist μ d f.1 g.1 < ⊤ := by
  rcases isEmpty_or_nonempty Z with hEmpty | hNe
  · have hQ : Nonempty Q := by
      by_contra hQ; rw [not_nonempty_iff] at hQ
      have h0 : μ Set.univ = 0 := by simp [eq_empty_of_isEmpty (Set.univ : Set Q)]
      exact one_ne_zero (measure_univ.symm.trans h0)
    exact isEmptyElim (f.1 hQ.some)
  · obtain ⟨a⟩ := hNe
    have htri : ∀ t : Q, ENNReal.ofReal (d (f.1 t) (g.1 t)) ≤
        ENNReal.ofReal (d (f.1 t) a) + ENNReal.ofReal (d a (g.1 t)) := fun t ↦
      (ENNReal.ofReal_le_ofReal (d.dist_triangle (f.1 t) a (g.1 t))).trans_eq
        (ENNReal.ofReal_add (d.dist_nonneg (f.1 t) a) (d.dist_nonneg a (g.1 t)))
    have hle : borelMapEDist μ d f.1 g.1 ≤ borelMapEDist μ d f.1 (BorelMap.const Q a) +
        borelMapEDist μ d (BorelMap.const Q a) g.1 :=
      (lintegral_mono htri).trans_eq (lintegral_add_left (f.1.measurable_ofReal_dist_right d a) _)
    rw [borelMapEDist_comm μ d (BorelMap.const Q a) g.1] at hle
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨f.2 d hd a, g.2 d hd a⟩)

/-- Every pair in `MeasurableMapSpace Q μ Z ℭ` has finite extended $L^1$ distance for `d ∈ ℭ`. -/
theorem measurableMapEDist_lt_top (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (f g : MeasurableMapSpace Q μ Z ℭ) : measurableMapEDist μ d f.1 g.1 < ⊤ := by
  rcases f with ⟨f₁, hf₁⟩; rcases g with ⟨g₁, hg₁⟩
  induction f₁ using Quotient.inductionOn with
  | h f₀ =>
    induction g₁ using Quotient.inductionOn with
    | h g₀ => exact borelMapEDist_lt_top μ hd ⟨f₀, hf₁⟩ ⟨g₀, hg₁⟩

/-- Coercing `measurableMapDist μ d f g` back to `ℝ≥0∞` recovers `measurableMapEDist` for `d ∈ ℭ`.
-/
@[simp]
theorem ofReal_measurableMapDist (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (f g : MeasurableMapSpace Q μ Z ℭ) :
    ENNReal.ofReal (measurableMapDist μ d f g) = measurableMapEDist μ d f.1 g.1 :=
  ENNReal.ofReal_toReal (measurableMapEDist_lt_top μ hd f g).ne

private lemma abs_measurableMapDist_sub_le (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z} (hd : d ∈ ℭ) (he : e ∈ ℭ)
    (f g : MeasurableMapSpace Q μ Z ℭ) :
    |measurableMapDist μ d f g - measurableMapDist μ e f g| ≤ (edist d e).toReal := by
  have hde : edist d e < ⊤ := CompatibleMetric.FiniteDistClass.edist_lt_top hd he
  let C : ℝ := (edist d e).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hbound : ∀ x y : Z, |d x y - e x y| ≤ C :=
    (CompatibleMetric.edist_le_ofReal_iff hC0).mp (by rw [ENNReal.ofReal_toReal hde.ne])
  have hdir : ∀ {d₁ d₂ : CompatibleMetric Z}, d₁ ∈ ℭ → d₂ ∈ ℭ →
      (∀ x y : Z, d₁ x y ≤ d₂ x y + C) →
      measurableMapDist μ d₁ f g ≤ measurableMapDist μ d₂ f g + C := by
    intro d₁ d₂ hd₁ hd₂ hxy
    rcases f with ⟨f₁, hf₁⟩; rcases g with ⟨g₁, hg₁⟩
    induction f₁ using Quotient.inductionOn with
    | h f₀ =>
      induction g₁ using Quotient.inductionOn with
      | h g₀ =>
        have hpt : ∀ t : Q, ENNReal.ofReal (d₁ (f₀ t) (g₀ t)) ≤
            ENNReal.ofReal (d₂ (f₀ t) (g₀ t)) + ENNReal.ofReal C := fun t ↦
          (ENNReal.ofReal_le_ofReal (hxy (f₀ t) (g₀ t))).trans_eq
            (ENNReal.ofReal_add (d₂.dist_nonneg _ _) hC0)
        have hle := lintegral_le_lintegral_add_const μ hpt
        have hfin₂ : borelMapEDist μ d₂ f₀ g₀ ≠ ⊤ :=
          (borelMapEDist_lt_top μ hd₂ ⟨f₀, hf₁⟩ ⟨g₀, hg₁⟩).ne
        have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₂, ENNReal.ofReal_ne_top⟩) hle
        rwa [ENNReal.toReal_add hfin₂ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hC0] at htr
  exact abs_sub_le_iff.mpr
    ⟨by linarith [hdir hd he fun x y ↦ by linarith [(abs_le.mp (hbound x y)).2]],
     by linarith [hdir he hd fun x y ↦ by linarith [(abs_le.mp (hbound x y)).1]]⟩

/-- Supremum extended distance between `measurableMapDist μ d` and `measurableMapDist μ e` equals
`edist d e` for all `d, e ∈ ℭ` over any Borel probability space `(Q, μ)`. -/
theorem iSup_edist_measurableMapDist (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z} (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    (⨆ (f : MeasurableMapSpace Q μ Z ℭ) (g : MeasurableMapSpace Q μ Z ℭ),
      edist (measurableMapDist μ d f g) (measurableMapDist μ e f g)) = edist d e := by
  have hde : edist d e < ⊤ := CompatibleMetric.FiniteDistClass.edist_lt_top hd he
  refine le_antisymm (iSup₂_le fun f g ↦ ?_) ?_
  · rw [edist_dist, Real.dist_eq]
    exact (ENNReal.ofReal_le_ofReal (abs_measurableMapDist_sub_le μ hd he f g)).trans_eq
      (ENNReal.ofReal_toReal hde.ne)
  · rw [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def]
    refine iSup_le fun p ↦ ?_
    let f := measurableMapEmb Q μ ℭ p.1; let g := measurableMapEmb Q μ ℭ p.2
    have heq : ENNReal.ofReal |d p.1 p.2 - e p.1 p.2| =
        edist (measurableMapDist μ d f g) (measurableMapDist μ e f g) := by
      rw [edist_dist, Real.dist_eq, measurableMapDist_emb, measurableMapDist_emb]
    exact heq ▸ le_iSup₂ (f := fun u v : MeasurableMapSpace Q μ Z ℭ ↦
      edist (measurableMapDist μ d u v) (measurableMapDist μ e u v)) f g

end BasicProperties

/-! ### 3. Uniform compatible-metric comparison along continuous maps on compact spaces -/

/-- For any two compatible metrics `d, e` on `Y` and any continuous map `q : K → Y` from a compact
space `K`, every `ε > 0` admits `η > 0` such that `d (q t) y < η` implies `e (q t) y < ε` uniformly
over all `t : K` and `y : Y`. -/
theorem exists_pos_forall_lt_of_isCompact_continuous {Y K : Type*} [TopologicalSpace Y]
    [TopologicalSpace K] [CompactSpace K] (d e : CompatibleMetric Y) {q : K → Y}
    (hq : Continuous q) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ t : K, ∀ y : Y, d (q t) y < η → e (q t) y < ε := by
  rcases isEmpty_or_nonempty K with hEmpty | hNe
  · exact ⟨1, one_pos, fun t ↦ isEmptyElim t⟩
  · have hε2 : 0 < ε / 2 := half_pos hε
    have hpt : ∀ s : K, ∃ ηs > 0, ∀ y : Y, d (q s) y < 2 * ηs → e (q s) y < ε / 2 := fun s ↦ by
      have hopen : IsOpen {y : Y | e (q s) y < ε / 2} := by
        let _ : MetricSpace Y := e.toMetricSpace
        exact isOpen_Iio.preimage (continuous_dist.comp (continuous_const.prodMk continuous_id))
      obtain ⟨δ, hδ, hball⟩ := (d.isOpen_iff _).mp hopen (q s) (by simp [hε2])
      exact ⟨δ / 2, half_pos hδ, fun y hy ↦ hball y (by linarith)⟩
    choose ηs hηs_pos hηs_ball using hpt
    let U : K → Set K := fun s ↦ {t : K | d (q s) (q t) < ηs s ∧ e (q s) (q t) < ε / 2}
    have hU_open : ∀ s : K, IsOpen (U s) := fun s ↦ by
      have hc_d : Continuous (fun t : K ↦ d (q s) (q t)) := by
        let _ : MetricSpace Y := d.toMetricSpace
        exact continuous_dist.comp (continuous_const.prodMk hq)
      have hc_e : Continuous (fun t : K ↦ e (q s) (q t)) := by
        let _ : MetricSpace Y := e.toMetricSpace
        exact continuous_dist.comp (continuous_const.prodMk hq)
      exact (isOpen_Iio.preimage hc_d).inter (isOpen_Iio.preimage hc_e)
    obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open
      (fun t _ ↦ mem_iUnion.mpr ⟨t, by simp [U, hηs_pos t, hε2]⟩)
    have hF_ne : F.Nonempty := by
      obtain ⟨s, hs⟩ := mem_iUnion.mp (hF_cov (mem_univ hNe.some))
      exact ⟨s, (mem_iUnion.mp hs).1⟩
    refine ⟨F.inf' hF_ne ηs, (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ hηs_pos s, fun t y hdy ↦ ?_⟩
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hF_cov (mem_univ t))
    obtain ⟨hsF, htU⟩ := mem_iUnion.mp hs
    have hesy : e (q s) y < ε / 2 := hηs_ball s y (by
      linarith [Finset.inf'_le ηs hsF, d.dist_triangle (q s) (q t) y, htU.1])
    have htri_e := e.dist_triangle (q t) (q s) y
    rw [e.dist_comm (q t) (q s)] at htri_e
    linarith [htU.2]

/-! ### 4. Bogachev separability and Lusin topology invariance over Polish probability spaces -/

section PolishDomain

private lemma exists_sigmaDiscrete_open_basis (Z : Type*) [TopologicalSpace Z] [MetrizableSpace Z] :
    ∃ ℱ : ℕ → Set (Set Z), IsTopologicalBasis (⋃ n : ℕ, ℱ n) ∧
      (∀ n : ℕ, IsDiscreteCollection (ℱ n)) ∧ (∀ n : ℕ, ∀ U ∈ ℱ n, IsOpen U) := by
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  let 𝒰 : ℕ → Set (Set Z) := fun n ↦ Set.range fun x : Z ↦ Metric.ball x (1 / ((n : ℝ) + 1))
  have hdev : IsStrongDevelopment 𝒰 := by
    rw [isStrongDevelopment_iff]
    refine ⟨fun n ↦ Set.isOpenCover_iff.mpr ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩,
      fun x W hxW ↦ ?_⟩
    · rintro _ ⟨y, rfl⟩; exact Metric.isOpen_ball
    · exact mem_sUnion.mpr ⟨Metric.ball x (1 / ((n : ℝ) + 1)), ⟨x, rfl⟩,
        Metric.mem_ball_self (by positivity)⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hxW
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
      let r : ℝ := 1 / ((n : ℝ) + 1)
      refine ⟨Metric.ball x r, Metric.ball_mem_nhds x (by positivity), n, fun y hy ↦ hball ?_⟩
      rcases mem_sUnion.mp hy with ⟨U, ⟨⟨c, rfl⟩, z, hzV, hzU⟩, hyU⟩
      rw [Metric.mem_ball] at hzV hzU hyU ⊢
      have h1 : dist y z ≤ dist y c + dist z c := by rw [dist_comm z c]; exact dist_triangle y c z
      have h2 : dist y x ≤ dist y z + dist z x := dist_triangle y z x
      change r < ε / 3 at hn; linarith
  obtain ⟨ℬ, hℬ, hσ⟩ := exists_isSigmaDiscreteCollection_isTopologicalBasis_of_isStrongDevelopment
    hdev
  rcases isSigmaDiscreteCollection_iff.mp hσ with ⟨ℱ, rfl, hℱ_disc⟩
  exact ⟨ℱ, hℬ, hℱ_disc, fun n U hU ↦ hℬ.isOpen (mem_iUnion.mpr ⟨n, hU⟩)⟩

private lemma countable_pos_preimage_of_pairwiseDisjoint {Q Z : Type*}
    [MeasurableSpace Q] [TopologicalSpace Z] (μ : Measure Q) [IsFiniteMeasure μ]
    {q : Q → Z} (hq : @Measurable Q Z ‹_› (borel Z) q) {𝒢 : Set (Set Z)}
    (hdisj : 𝒢.Pairwise Disjoint) (hopen : ∀ U ∈ 𝒢, IsOpen U) :
    {U ∈ 𝒢 | μ (q ⁻¹' U) ≠ 0}.Countable := by
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let S : ℕ → Set (Set Z) := fun k ↦ {U ∈ 𝒢 | (k : ℝ≥0∞)⁻¹ ≤ μ (q ⁻¹' U)}
  have hsub : {U ∈ 𝒢 | μ (q ⁻¹' U) ≠ 0} ⊆ ⋃ k : ℕ, S k := fun U ⟨hU𝒢, hne⟩ ↦ by
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hne; exact mem_iUnion.mpr ⟨k, hU𝒢, hk.le⟩
  refine (countable_iUnion fun k ↦ ?_).mono hsub
  by_cases hk0 : k = 0
  · subst hk0
    have hemp : S 0 = ∅ := by
      ext U; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ htop; rw [Nat.cast_zero, ENNReal.inv_zero, top_le_iff] at htop
      exact measure_ne_top μ (q ⁻¹' U) htop
    simp [hemp]
  · have hkinv : (k : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)
    refine Set.Finite.countable (by_contra fun hinf ↦ ?_)
    have : Infinite ↥(S k) := infinite_coe_iff.mpr (Set.not_finite.mp hinf)
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt hkinv (measure_ne_top μ Set.univ)
    let emb : Fin m ↪ ↥(S k) := Fin.valEmbedding.trans (Infinite.natEmbedding ↥(S k))
    have hmeas_i : ∀ i : Fin m, MeasurableSet (q ⁻¹' (emb i).1) :=
      fun i ↦ hq (hopen (emb i).1 (emb i).2.1).measurableSet
    have hdisj_i : Pairwise fun i j : Fin m ↦ Disjoint (q ⁻¹' (emb i).1) (q ⁻¹' (emb j).1) :=
      fun i j hij ↦ (hdisj (emb i).2.1 (emb j).2.1 fun heq ↦ hij (emb.injective
        (Subtype.ext heq))).preimage q
    have hsum : (m : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ ≤ μ Set.univ := by
      calc
        (m : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ = ∑ _i : Fin m, (k : ℝ≥0∞)⁻¹ := by simp
        _ ≤ ∑ i : Fin m, μ (q ⁻¹' (emb i).1) := Finset.sum_le_sum fun i _ ↦ (emb i).2.2
        _ = μ (⋃ i ∈ (Finset.univ : Finset (Fin m)), q ⁻¹' (emb i).1) :=
          (measure_biUnion_finset (fun i _ j _ hij ↦ hdisj_i hij) fun i _ ↦ hmeas_i i).symm
        _ ≤ μ Set.univ := measure_mono (subset_univ _)
    exact hm.not_ge hsum

private lemma measure_biUnion_preimage_null_of_pairwiseDisjoint {Q Z : Type*}
    [TopologicalSpace Q] [PolishSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [TopologicalSpace Z] (μ : Measure Q) [IsFiniteMeasure μ]
    {q : Q → Z} (hq : @Measurable Q Z ‹_› (borel Z) q) {𝒢 : Set (Set Z)}
    (hdisj : 𝒢.Pairwise Disjoint) (hopen : ∀ U ∈ 𝒢, IsOpen U)
    (hzero : ∀ U ∈ 𝒢, μ (q ⁻¹' U) = 0) :
    μ (⋃ U ∈ 𝒢, q ⁻¹' U) = 0 := by
  classical
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let ℱ₀ : Set (Set Z) := {U ∈ 𝒢 | (q ⁻¹' U).Nonempty}
  have heq_union : (⋃ U ∈ 𝒢, q ⁻¹' U) = ⋃ U ∈ ℱ₀, q ⁻¹' U := by
    ext t; simp only [mem_iUnion, exists_prop, ℱ₀, mem_ofPred_eq]
    exact ⟨fun ⟨U, hU, ht⟩ ↦ ⟨U, ⟨hU, t, ht⟩, ht⟩, fun ⟨U, ⟨hU, _⟩, ht⟩ ↦ ⟨U, hU, ht⟩⟩
  rw [heq_union]
  let B : Set Q := ⋃ U ∈ ℱ₀, q ⁻¹' U
  change μ B = 0
  by_contra hB_ne
  have hℱ₀_disj : ℱ₀.Pairwise Disjoint := hdisj.mono fun _ h ↦ h.1
  have hpre_meas : ∀ 𝒮 : Set ↥ℱ₀, MeasurableSet (⋃ U ∈ 𝒮, q ⁻¹' U.1) := fun 𝒮 ↦ by
    have heq : (⋃ U ∈ 𝒮, q ⁻¹' U.1) = q ⁻¹' (⋃ U ∈ 𝒮, U.1) := by ext; simp
    rw [heq]; exact hq (isOpen_biUnion fun U _ ↦ hopen U.1 U.2.1).measurableSet
  have hB_meas : MeasurableSet B := by convert hpre_meas Set.univ using 1; ext t; simp [B]
  let pt : ↥ℱ₀ → Q := fun U ↦ U.2.2.some
  have hpt_mem : ∀ U : ↥ℱ₀, q (pt U) ∈ U.1 := fun U ↦ U.2.2.some_mem
  have hpt_inj : Injective pt := fun U₁ U₂ h ↦ Subtype.ext <|
    by_contra fun hne ↦ disjoint_left.mp (hℱ₀_disj U₁.2 U₂.2 hne) (hpt_mem U₁) (h ▸ hpt_mem U₂)
  have hD_card : #(Set.range pt) ≤ #(ULift (ℕ → Bool)) := by
    calc
      #(Set.range pt) ≤ #(Set.univ : Set Q) := Cardinal.mk_le_mk_of_subset (subset_univ _)
      _ ≤ Cardinal.continuum :=
        (isClosed_univ.analyticSet : AnalyticSet (Set.univ : Set Q)).mk_le_continuum
      _ = Cardinal.lift #(ℕ → Bool) := by
        rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]; simp only [Cardinal.lift_id]
        rw [Cardinal.two_power_aleph0, Cardinal.lift_continuum]
      _ = #(ULift (ℕ → Bool)) := (Cardinal.mk_uLift (ℕ → Bool)).symm
  obtain ⟨embD⟩ := (Cardinal.le_def _ _).mp hD_card
  let j : ↥ℱ₀ → (ℕ → Bool) := fun U ↦ (embD ⟨pt U, mem_range_self U⟩).down
  have hj_inj : Injective j := fun U₁ U₂ h ↦
    hpt_inj (congrArg Subtype.val (embD.injective (ULift.ext h)))
  have huniq : ∀ {t : Q} {U₁ U₂ : ↥ℱ₀}, t ∈ q ⁻¹' U₁.1 → t ∈ q ⁻¹' U₂.1 → U₁ = U₂ :=
    fun {t U₁ U₂} h₁ h₂ ↦ Subtype.ext <|
      by_contra fun hne ↦ disjoint_left.mp (hℱ₀_disj U₁.2 U₂.2 hne) h₁ h₂
  let g : Q → (ℕ → Bool) := fun t ↦
    if ht : ∃ U : ↥ℱ₀, t ∈ q ⁻¹' U.1 then j ht.choose else fun _ ↦ false
  have hg_on : ∀ {t : Q} (U : ↥ℱ₀), t ∈ q ⁻¹' U.1 → g t = j U := fun {t} U htU ↦ by
    have hex : ∃ U' : ↥ℱ₀, t ∈ q ⁻¹' U'.1 := ⟨U, htU⟩
    simp only [g, hex, ↓reduceDIte]; rw [huniq hex.choose_spec htU]
  have hg_off : ∀ {t : Q}, t ∉ B → g t = fun _ ↦ false := fun {t} htB ↦
    dite_eq_right_iff.mpr fun ⟨U, htU⟩ ↦ (htB (mem_iUnion₂.mpr ⟨U.1, U.2, htU⟩)).elim
  have hg_meas : Measurable g := fun V _ ↦ by
    have hpre : g ⁻¹' V = (if (fun _ ↦ false) ∈ V then Bᶜ else ∅) ∪
        (⋃ U ∈ {U : ↥ℱ₀ | j U ∈ V}, q ⁻¹' U.1) := by
      ext t
      by_cases htB : t ∈ B
      · obtain ⟨U₀, hU₀, htU₀⟩ := mem_iUnion₂.mp htB
        let U : ↥ℱ₀ := ⟨U₀, hU₀⟩
        have hnotBc : t ∉ (if (fun _ ↦ false) ∈ V then Bᶜ else ∅) := by split_ifs <;> simp [htB]
        simp only [mem_preimage, hg_on U htU₀, mem_union, hnotBc, false_or, mem_iUnion,
          exists_prop, mem_ofPred_eq]
        exact ⟨fun hjV ↦ ⟨U, hjV, htU₀⟩,
          fun ⟨U', hjV', htU'⟩ ↦ huniq (U₁ := U) htU₀ htU' ▸ hjV'⟩
      · have hnotU : t ∉ ⋃ U ∈ {U : ↥ℱ₀ | j U ∈ V}, q ⁻¹' U.1 := fun hmem ↦ by
          rcases mem_iUnion₂.mp hmem with ⟨U, -, htU⟩
          exact htB (mem_iUnion₂.mpr ⟨U.1, U.2, htU⟩)
        simp only [mem_preimage, hg_off htB, mem_union, hnotU, or_false]
        split_ifs with hfV <;> simp [hfV, htB]
    rw [hpre]
    exact MeasurableSet.union (by split_ifs; exacts [hB_meas.compl, .empty]) (hpre_meas _)
  let ν : Measure (ℕ → Bool) := (μ.restrict B).map g
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (μ.restrict B) g
  let E : Set (ℕ → Bool) := g '' B
  have hE_null : NullMeasurableSet E ν := (hB_meas.analyticSet_image hg_meas).nullMeasurableSet ν
  obtain ⟨E₁, hE₁_sub, hE₁_meas, hE₁_ae⟩ := hE_null.exists_measurable_subset_ae_eq
  have hνE₁_ne : ν E₁ ≠ 0 := by
    have hle : μ B ≤ ν E₁ := by
      calc
        μ B = (μ.restrict B) B := (Measure.restrict_apply_self μ B).symm
        _ ≤ (μ.restrict B) (g ⁻¹' E) := measure_mono (subset_preimage_image g B)
        _ = ν E := (Measure.map_apply₀ hg_meas.aemeasurable hE_null).symm
        _ = ν E₁ := measure_congr hE₁_ae.symm
    exact fun h0 ↦ hB_ne (le_antisymm (h0 ▸ hle) zero_le)
  have hν_pt : ∀ y ∈ E₁, ν {y} = 0 := fun y hy ↦ by
    rcases hE₁_sub hy with ⟨t, htB, rfl⟩
    obtain ⟨U₀, hU₀, htU₀⟩ := mem_iUnion₂.mp htB
    let U : ↥ℱ₀ := ⟨U₀, hU₀⟩
    rw [hg_on U htU₀, Measure.map_apply hg_meas (measurableSet_singleton (j U)),
      Measure.restrict_apply (hg_meas (measurableSet_singleton (j U)))]
    have hsub_pt : g ⁻¹' {j U} ∩ B ⊆ q ⁻¹' U.1 := fun s ⟨hgs, hsB⟩ ↦ by
      obtain ⟨U₁, hU₁, hsU₁⟩ := mem_iUnion₂.mp hsB
      have heqU : (⟨U₁, hU₁⟩ : ↥ℱ₀) = U :=
        hj_inj ((hg_on ⟨U₁, hU₁⟩ hsU₁).symm.trans (mem_singleton_iff.mp hgs))
      exact heqU ▸ hsU₁
    exact le_antisymm ((measure_mono hsub_pt).trans_eq (hzero U.1 U.2.1)) zero_le
  have hE₁_ncnt : ¬ E₁.Countable := fun hcnt ↦ hνE₁_ne <| by
    rw [← biUnion_of_singleton E₁]; exact (measure_biUnion_null_iff hcnt).mpr hν_pt
  have hE₁_card : #↥E₁ = Cardinal.continuum :=
    hE₁_meas.mk_eq_continuum_of_not_countable hE₁_ncnt
  have himg_sub : ∀ A : Set (ℕ → Bool), A ⊆ E₁ →
      g '' (⋃ U ∈ {U : ↥ℱ₀ | j U ∈ A}, q ⁻¹' U.1) = A := fun A hAE₁ ↦ by
    ext y; simp only [mem_image, mem_iUnion, exists_prop, mem_ofPred_eq]
    refine ⟨fun ⟨t, ⟨U, hjU, htU⟩, hgt⟩ ↦ hgt ▸ (hg_on U htU ▸ hjU), fun hyA ↦ ?_⟩
    rcases hE₁_sub (hAE₁ hyA) with ⟨t, htB, rfl⟩
    obtain ⟨U₀, hU₀, htU₀⟩ := mem_iUnion₂.mp htB
    exact ⟨t, ⟨⟨U₀, hU₀⟩, hg_on ⟨U₀, hU₀⟩ htU₀ ▸ hyA, htU₀⟩, rfl⟩
  have hmeas_all : ∀ A : Set (ℕ → Bool), A ⊆ E₁ → MeasurableSet A := fun A hAE₁ ↦ by
    have hA_ana : AnalyticSet A := himg_sub A hAE₁ ▸ (hpre_meas _).analyticSet_image hg_meas
    have hAc_ana : AnalyticSet (E₁ \ A) :=
      himg_sub (E₁ \ A) sdiff_subset ▸ (hpre_meas _).analyticSet_image hg_meas
    obtain ⟨W, hAW, hdisjW, hW_meas⟩ :=
      hA_ana.measurablySeparable hAc_ana disjoint_sdiff_self_right
    have heqA : A = E₁ ∩ W := Subset.antisymm (subset_inter hAE₁ hAW) fun x ⟨hxE₁, hxW⟩ ↦
      by_contra fun hxA ↦ disjoint_left.mp hdisjW ⟨hxE₁, hxA⟩ hxW
    exact heqA ▸ hE₁_meas.inter hW_meas
  have hgen : (inferInstance : MeasurableSpace (ℕ → Bool)) =
      MeasurableSpace.generateFrom (countableBasis (ℕ → Bool)) := by
    rw [BorelSpace.measurable_eq (α := ℕ → Bool)]
    exact borel_eq_generateFrom_of_subbasis (isBasis_countableBasis (ℕ → Bool)).eq_generateFrom
  have hmeas_iff : ∀ W : Set (ℕ → Bool), MeasurableSet W ↔
      @MeasurableSet (ℕ → Bool) (MeasurableSpace.generateFrom (countableBasis (ℕ → Bool))) W :=
    fun W ↦ by rw [← hgen]
  have hmeas_card : #{W : Set (ℕ → Bool) | MeasurableSet W} ≤ Cardinal.continuum := by
    simp_rw [hmeas_iff]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum
      ((countable_countableBasis (ℕ → Bool)).le_aleph0.trans Cardinal.aleph0_le_continuum)
  let toMeas : Set ↥E₁ → {W : Set (ℕ → Bool) | MeasurableSet W} := fun S ↦
    ⟨Subtype.val '' S, hmeas_all _ (Subtype.coe_image_subset E₁ S)⟩
  have htoMeas_inj : Injective toMeas := fun S₁ S₂ h ↦
    Subtype.coe_injective.image_injective (congrArg Subtype.val h)
  have hcantor_le : 2 ^ Cardinal.continuum ≤ Cardinal.continuum := by
    calc
      2 ^ Cardinal.continuum = #(Set ↥E₁) := by rw [← hE₁_card, Cardinal.mk_set]
      _ ≤ #{W : Set (ℕ → Bool) | MeasurableSet W} := Cardinal.mk_le_of_injective htoMeas_inj
      _ ≤ Cardinal.continuum := hmeas_card
  exact (Cardinal.cantor Cardinal.continuum).not_ge hcantor_le

/-- **Bogachev's separability theorem for Borel maps from Polish spaces**
(Bogachev, *Measure Theory*, Vol. II): every Borel measurable map `q : Q → Z` from a
Polish space `Q` with a finite Borel measure `μ` into a metrizable space `Z` is `μ`-almost
everywhere strongly measurable. -/
theorem aestronglyMeasurable_of_measurable_borel {Q Z : Type*}
    [TopologicalSpace Q] [PolishSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [TopologicalSpace Z] [MetrizableSpace Z] (μ : Measure Q) [IsFiniteMeasure μ]
    {q : Q → Z} (hq : @Measurable Q Z ‹_› (borel Z) q) : AEStronglyMeasurable q μ := by
  obtain ⟨ℱ, hℬ, hℱ_disc, hℱ_open⟩ := exists_sigmaDiscrete_open_basis Z
  let 𝒩 : ℕ → Set (Set Z) := fun n ↦ {U ∈ ℱ n | μ (q ⁻¹' U) = 0}
  let 𝒞 : Set (Set Z) := ⋃ n : ℕ, {U ∈ ℱ n | μ (q ⁻¹' U) ≠ 0}
  have h𝒞_cnt : 𝒞.Countable := countable_iUnion fun n ↦
    countable_pos_preimage_of_pairwiseDisjoint μ hq (hℱ_disc n).pairwiseDisjoint (hℱ_open n)
  have h𝒩_null : ∀ n : ℕ, μ (⋃ U ∈ 𝒩 n, q ⁻¹' U) = 0 := fun n ↦
    measure_biUnion_preimage_null_of_pairwiseDisjoint μ hq
      ((hℱ_disc n).pairwiseDisjoint.mono fun _ h ↦ h.1)
      (fun U hU ↦ hℱ_open n U hU.1) (fun _ hU ↦ hU.2)
  let S : Set Z := (⋃ n : ℕ, ⋃ U ∈ 𝒩 n, U)ᶜ
  have hae_S : ∀ᵐ t ∂μ, q t ∈ S := by
    rw [ae_iff]
    have hcompl : {t : Q | ¬ q t ∈ S} = ⋃ n : ℕ, ⋃ U ∈ 𝒩 n, q ⁻¹' U := by ext t; simp [S]
    rw [hcompl]; exact measure_iUnion_null h𝒩_null
  have hS_sep : IsSeparable S := by
    let ℬ_S : Set (Set ↥S) := (fun U : Set Z ↦ ((↑) : ↥S → Z) ⁻¹' U) '' 𝒞
    have hℬ_S_basis : IsTopologicalBasis ℬ_S := by
      refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨U, hU𝒞, rfl⟩
        rcases mem_iUnion.mp hU𝒞 with ⟨n, hUℱ, -⟩
        exact isOpen_induced (hℱ_open n U hUℱ)
      · intro x W hxW hWopen
        obtain ⟨W₀, hW₀_open, rfl⟩ := isOpen_induced_iff.mp hWopen
        obtain ⟨U, hUℬ, hxU, hUW₀⟩ := hℬ.exists_subset_of_mem_open hxW hW₀_open
        obtain ⟨n, hUℱ⟩ := mem_iUnion.mp hUℬ
        have hne0 : μ (q ⁻¹' U) ≠ 0 := fun h0 ↦
          x.2 (mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨U, ⟨hUℱ, h0⟩, hxU⟩⟩)
        exact ⟨((↑) : ↥S → Z) ⁻¹' U, ⟨U, mem_iUnion.mpr ⟨n, hUℱ, hne0⟩, rfl⟩, hxU,
          preimage_mono hUW₀⟩
    have : SecondCountableTopology ↥S := ⟨⟨ℬ_S, h𝒞_cnt.image _, hℬ_S_basis.eq_generateFrom⟩⟩
    exact IsSeparable.of_subtype S
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  exact aestronglyMeasurable_iff_aemeasurable_separable.mpr ⟨hq.aemeasurable, S, hS_sep, hae_S⟩

/-- Every `BorelMap Q Z` on a Polish finite-measure space `(Q, μ)` into a metrizable space `Z` is
`AEStronglyMeasurable`. -/
theorem BorelMap.aestronglyMeasurable {Q Z : Type*}
    [TopologicalSpace Q] [PolishSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [TopologicalSpace Z] [MetrizableSpace Z] (μ : Measure Q) [IsFiniteMeasure μ]
    (f : BorelMap Q Z) : AEStronglyMeasurable f μ :=
  aestronglyMeasurable_of_measurable_borel μ f.measurable_toFun

private lemma aemeasurable_ofReal_dist_borelMap {Q Z : Type*}
    [TopologicalSpace Q] [PolishSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [TopologicalSpace Z] [MetrizableSpace Z] (μ : Measure Q) [IsFiniteMeasure μ]
    (d : CompatibleMetric Z) (f g : BorelMap Q Z) :
    AEMeasurable (fun t : Q ↦ ENNReal.ofReal (d (f t) (g t))) μ := by
  let _ : MetricSpace Z := d.toMetricSpace
  exact (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
    ((f.aestronglyMeasurable μ).dist (g.aestronglyMeasurable μ))).aemeasurable

private lemma setLIntegral_le_mul_of_forall_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) {h : α → ℝ≥0∞} {c : ℝ≥0∞} (hle : ∀ t ∈ s, h t ≤ c) :
    (∫⁻ t in s, h t ∂μ) ≤ c * μ s := by
  have hpt : ∀ t : α, s.indicator h t ≤ s.indicator (fun _ ↦ c) t := fun t ↦ by
    by_cases ht : t ∈ s <;> simp [ht, hle t]
  calc
    (∫⁻ t in s, h t ∂μ) = ∫⁻ t, s.indicator h t ∂μ := (lintegral_indicator hs h).symm
    _ ≤ ∫⁻ t, s.indicator (fun _ ↦ c) t ∂μ := lintegral_mono hpt
    _ = c * μ s := by rw [lintegral_indicator hs, setLIntegral_const]

section MetricAndTopology

variable {Q Z : Type*} [TopologicalSpace Q] [PolishSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [TopologicalSpace Z] [MetrizableSpace Z]

/-- Triangle inequality for `measurableMapEDist` over a Polish probability space. -/
theorem measurableMapEDist_triangle (μ : Measure Q) [IsProbabilityMeasure μ]
    (d : CompatibleMetric Z) (f g h : MeasurableMapQuot Q μ Z) :
    measurableMapEDist μ d f h ≤ measurableMapEDist μ d f g + measurableMapEDist μ d g h := by
  induction f using Quotient.inductionOn with
  | h f₀ =>
    induction g using Quotient.inductionOn with
    | h g₀ =>
      induction h using Quotient.inductionOn with
      | h h₀ =>
        have hpt : ∀ t : Q, ENNReal.ofReal (d (f₀ t) (h₀ t)) ≤
            ENNReal.ofReal (d (f₀ t) (g₀ t)) + ENNReal.ofReal (d (g₀ t) (h₀ t)) := fun t ↦
          (ENNReal.ofReal_le_ofReal (d.dist_triangle _ _ _)).trans_eq
            (ENNReal.ofReal_add (d.dist_nonneg _ _) (d.dist_nonneg _ _))
        exact (lintegral_mono hpt).trans_eq
          (lintegral_add_left' (aemeasurable_ofReal_dist_borelMap μ d f₀ g₀) _)

/-- Triangle inequality for `measurableMapDist` over a Polish probability space. -/
theorem measurableMapDist_triangle (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (f g h : MeasurableMapSpace Q μ Z ℭ) :
    measurableMapDist μ d f h ≤ measurableMapDist μ d f g + measurableMapDist μ d g h := by
  have hle := measurableMapEDist_triangle μ d f.1 g.1 h.1
  have hfg := (measurableMapEDist_lt_top μ hd f g).ne
  have hgh := (measurableMapEDist_lt_top μ hd g h).ne
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfg, hgh⟩) hle
  rwa [ENNReal.toReal_add hfg hgh] at htr

/-- Vanishing `measurableMapDist` implies equality in `MeasurableMapSpace Q μ Z ℭ`. -/
theorem eq_of_measurableMapDist_eq_zero (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    {f g : MeasurableMapSpace Q μ Z ℭ} (h0 : measurableMapDist μ d f g = 0) : f = g := by
  have hed : measurableMapEDist μ d f.1 g.1 = 0 := by
    rw [← ofReal_measurableMapDist μ hd f g, h0, ENNReal.ofReal_zero]
  rcases f with ⟨f₁, hf₁⟩; rcases g with ⟨g₁, hg₁⟩
  induction f₁ using Quotient.inductionOn with
  | h f₀ =>
    induction g₁ using Quotient.inductionOn with
    | h g₀ =>
      refine Subtype.ext ?_
      change MeasurableMapQuot.mk μ f₀ = MeasurableMapQuot.mk μ g₀
      rw [MeasurableMapQuot.mk_eq_mk_iff]
      have hae0 := (lintegral_eq_zero_iff' (aemeasurable_ofReal_dist_borelMap μ d f₀ g₀)).mp hed
      filter_upwards [hae0] with t ht
      exact d.eq_of_dist_eq_zero (le_antisymm (ENNReal.ofReal_eq_zero.mp ht) (d.dist_nonneg _ _))

/-- Metric space structure on `MeasurableMapSpace Q μ Z ℭ` induced by `d ∈ ℭ` over a Polish
probability space `(Q, μ)`. -/
@[instance_reducible]
noncomputable def measurableMapMetricSpaceOfMem (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ) :
    MetricSpace (MeasurableMapSpace Q μ Z ℭ) where
  dist := measurableMapDist μ d
  dist_self := measurableMapDist_self μ d
  dist_comm := measurableMapDist_comm μ d
  dist_triangle := measurableMapDist_triangle μ hd
  eq_of_dist_eq_zero := eq_of_measurableMapDist_eq_zero μ hd

private lemma exists_isCompact_sdiff_lt_continuousOn_borelMap (μ : Measure Q)
    [IsProbabilityMeasure μ] (q : BorelMap Q Z) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ K : Set Q, IsCompact K ∧ μ (Set.univ \ K) < ENNReal.ofReal η₀ ∧ ContinuousOn q K := by
  have : μ.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ
  have hη2 : 0 < η₀ / 2 := half_pos hη₀
  have hε_ne : ENNReal.ofReal (η₀ / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hη2).ne'
  obtain ⟨F, -, hF_closed, hF_lt, hcontF⟩ :=
    (q.aestronglyMeasurable μ).exists_isClosed_measure_sdiff_lt_continuousOn
      MeasurableSet.univ (measure_ne_top μ Set.univ) hε_ne
  obtain ⟨K, hKF, hK_cpt, hK_lt⟩ :=
    hF_closed.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top μ F) hε_ne
  refine ⟨K, hK_cpt, ?_, hcontF.mono hKF⟩
  have hsub : Set.univ \ K ⊆ (Set.univ \ F) ∪ (F \ K) := fun t ⟨ht, htK⟩ ↦
    by_cases (fun htF : t ∈ F ↦ Or.inr ⟨htF, htK⟩) (fun htF ↦ Or.inl ⟨ht, htF⟩)
  calc
    μ (Set.univ \ K) ≤ μ (Set.univ \ F) + μ (F \ K) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (η₀ / 2) + ENNReal.ofReal (η₀ / 2) := ENNReal.add_lt_add hF_lt hK_lt
    _ = ENNReal.ofReal η₀ := by rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]

/-- Uniform open-ball inclusion between `measurableMapDist μ d` and `measurableMapDist μ e` for any
`d, e ∈ ℭ` over a Polish probability space `(Q, μ)`. -/
theorem exists_pos_measurableMapDist_lt (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z} (hd : d ∈ ℭ) (he : e ∈ ℭ)
    (q : MeasurableMapSpace Q μ Z ℭ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : MeasurableMapSpace Q μ Z ℭ,
      measurableMapDist μ d q f < δ → measurableMapDist μ e q f < ε := by
  rcases q with ⟨q₁, hq₁⟩
  induction q₁ using Quotient.inductionOn with
  | h q₀ =>
    have hde : edist d e < ⊤ := CompatibleMetric.FiniteDistClass.edist_lt_top hd he
    let C : ℝ := (edist d e).toReal
    have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
    have hbound : ∀ x y : Z, e x y ≤ d x y + C := fun x y ↦ by
      have h := (CompatibleMetric.edist_le_ofReal_iff hC0).mp
        (by rw [ENNReal.ofReal_toReal hde.ne]) x y
      linarith [(abs_le.mp h).1]
    let η₀ : ℝ := min 1 (ε / (8 * (C + 1)))
    have hη₀_pos : 0 < η₀ := lt_min one_pos (by positivity)
    have hη₀_key : 2 * (η₀ + C) * η₀ < ε / 2 := by
      have h1 : η₀ + C ≤ C + 1 := by linarith [min_le_left 1 (ε / (8 * (C + 1)))]
      have hm := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (8 * (C + 1))))
        (by positivity : 0 ≤ 8 * (C + 1))
      rw [mul_div_cancel₀ ε (by positivity : 8 * (C + 1) ≠ 0)] at hm; nlinarith
    obtain ⟨K, hK_cpt, hK_meas_lt, hcontK⟩ :=
      exists_isCompact_sdiff_lt_continuousOn_borelMap μ q₀ hη₀_pos
    have hK_closed : IsClosed K := hK_cpt.isClosed
    have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_cpt
    obtain ⟨η₁, hη₁_pos, hη₁_ball⟩ := exists_pos_forall_lt_of_isCompact_continuous d e
      (continuousOn_iff_continuous_domRestrict.mp hcontK) (half_pos hε)
    let η : ℝ := min η₁ (η₀ / 2)
    have hη_pos : 0 < η := lt_min hη₁_pos (half_pos hη₀_pos)
    have hη_lt_η₀ : η < η₀ := (min_le_right η₁ (η₀ / 2)).trans_lt (half_lt_self hη₀_pos)
    have hK_imply : ∀ t ∈ K, ∀ y : Z, d (q₀ t) y < η → e (q₀ t) y < ε / 2 :=
      fun t htK y hlt ↦ hη₁_ball ⟨t, htK⟩ y (hlt.trans_le (min_le_left _ _))
    refine ⟨η ^ 2, sq_pos_of_pos hη_pos, fun f hdf ↦ ?_⟩
    rcases f with ⟨f₁, hf₁⟩
    induction f₁ using Quotient.inductionOn with
    | h f₀ =>
      let qS : MeasurableMapSpace Q μ Z ℭ := ⟨MeasurableMapQuot.mk μ q₀, hq₁⟩
      let fS : MeasurableMapSpace Q μ Z ℭ := ⟨MeasurableMapQuot.mk μ f₀, hf₁⟩
      change measurableMapDist μ d qS fS < η ^ 2 at hdf
      change measurableMapDist μ e qS fS < ε
      let gd : Q → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (d (q₀ t) (f₀ t))
      let ge : Q → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (e (q₀ t) (f₀ t))
      have hgd_aem : AEMeasurable gd μ := aemeasurable_ofReal_dist_borelMap μ d q₀ f₀
      let N : Set Q := toMeasurable μ {t : Q | hgd_aem.mk gd t ≠ gd t}
      have hN_null : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hgd_aem.ae_eq_mk.symm
      let R₁ : Set Q := {t : Q | ENNReal.ofReal η ≤ hgd_aem.mk gd t}
      let R : Set Q := R₁ ∪ N
      have hR_meas : MeasurableSet R :=
        (measurableSet_le measurable_const hgd_aem.measurable_mk).union
          (measurableSet_toMeasurable _ _)
      have hRc_lt : ∀ t ∈ Rᶜ, d (q₀ t) (f₀ t) < η := fun t htRc ↦ by
        have htR₁ : t ∉ R₁ := fun h ↦ htRc (Or.inl h)
        have heq_mk : hgd_aem.mk gd t = gd t :=
          by_contra fun hne ↦ htRc (Or.inr (subset_toMeasurable μ _ hne))
        have hlt : gd t < ENNReal.ofReal η := by rw [← heq_mk]; exact not_le.mp htR₁
        exact (ENNReal.ofReal_lt_ofReal_iff hη_pos).mp hlt
      have hμR_le : μ R ≤ ENNReal.ofReal η := by
        have hμR_eq : μ R = μ R₁ := le_antisymm
          ((measure_union_le R₁ N).trans_eq (by rw [hN_null, add_zero]))
          (measure_mono subset_union_left)
        have hmarkov : ENNReal.ofReal η * μ R₁ ≤ ∫⁻ t, gd t ∂μ := by
          rw [lintegral_congr_ae hgd_aem.ae_eq_mk]
          exact mul_meas_ge_le_lintegral hgd_aem.measurable_mk (ENNReal.ofReal η)
        have heq_d : ∫⁻ t, gd t ∂μ = ENNReal.ofReal (measurableMapDist μ d qS fS) :=
          (ofReal_measurableMapDist μ hd qS fS).symm
        have hint_lt : (∫⁻ t, gd t ∂μ) < ENNReal.ofReal η * ENNReal.ofReal η := by
          rw [heq_d, ← ENNReal.ofReal_mul hη_pos.le, ← sq]
          exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hη_pos)).mpr hdf
        have hmul_le := hmarkov.trans hint_lt.le
        have hne : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη_pos).ne'
        rw [hμR_eq]
        calc
          μ R₁ = (ENNReal.ofReal η)⁻¹ * (ENNReal.ofReal η * μ R₁) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_mul]
          _ ≤ (ENNReal.ofReal η)⁻¹ * (ENNReal.ofReal η * ENNReal.ofReal η) := by gcongr
          _ = ENNReal.ofReal η := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_mul]
      have hge_le_gd : ∀ t : Q, ge t ≤ gd t + ENNReal.ofReal C := fun t ↦
        (ENNReal.ofReal_le_ofReal (hbound _ _)).trans_eq
          (ENNReal.ofReal_add (d.dist_nonneg _ _) hC0)
      have hI_R : (∫⁻ t in R, ge t ∂μ) ≤ ENNReal.ofReal ((η₀ + C) * η₀) := by
        have heq_d : ∫⁻ t, gd t ∂μ = ENNReal.ofReal (measurableMapDist μ d qS fS) :=
          (ofReal_measurableMapDist μ hd qS fS).symm
        calc
          (∫⁻ t in R, ge t ∂μ) ≤ (∫⁻ t in R, gd t ∂μ) + ∫⁻ _ in R, ENNReal.ofReal C ∂μ :=
            (lintegral_mono hge_le_gd).trans_eq (lintegral_add_right gd measurable_const)
          _ ≤ (∫⁻ t, gd t ∂μ) + ENNReal.ofReal C * μ R := by
            rw [setLIntegral_const]; gcongr; exact Measure.restrict_le_self
          _ ≤ ENNReal.ofReal (η ^ 2) + ENNReal.ofReal C * ENNReal.ofReal η := by
            rw [heq_d]; exact add_le_add (ENNReal.ofReal_le_ofReal hdf.le) (by gcongr)
          _ = ENNReal.ofReal ((η + C) * η) := by
            rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (sq_nonneg η) (by positivity)]
            congr 1; ring
          _ ≤ ENNReal.ofReal ((η₀ + C) * η₀) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [hη_pos, hη_lt_η₀])
      have hI_RcK : (∫⁻ t in Rᶜ ∩ K, ge t ∂μ) ≤ ENNReal.ofReal (ε / 2) := by
        calc
          (∫⁻ t in Rᶜ ∩ K, ge t ∂μ) ≤ ENNReal.ofReal (ε / 2) * μ (Rᶜ ∩ K) :=
            setLIntegral_le_mul_of_forall_le μ (hR_meas.compl.inter hK_closed.measurableSet)
              fun t ht ↦ ENNReal.ofReal_le_ofReal (hK_imply t ht.2 (f₀ t) (hRc_lt t ht.1)).le
          _ ≤ ENNReal.ofReal (ε / 2) * μ Set.univ := by gcongr; exact subset_univ _
          _ = ENNReal.ofReal (ε / 2) := by simp
      have hI_RcdK : (∫⁻ t in Rᶜ \ K, ge t ∂μ) ≤ ENNReal.ofReal ((η₀ + C) * η₀) := by
        have hsub : Rᶜ \ K ⊆ Set.univ \ K := fun t ⟨_, htK⟩ ↦ ⟨mem_univ t, htK⟩
        calc
          (∫⁻ t in Rᶜ \ K, ge t ∂μ) ≤ ENNReal.ofReal (η₀ + C) * μ (Rᶜ \ K) :=
            setLIntegral_le_mul_of_forall_le μ (hR_meas.compl.diff hK_closed.measurableSet)
              fun t ht ↦ ENNReal.ofReal_le_ofReal
                (by linarith [hbound (q₀ t) (f₀ t), hRc_lt t ht.1])
          _ ≤ ENNReal.ofReal (η₀ + C) * ENNReal.ofReal η₀ := by
            gcongr; exact (measure_mono hsub).trans hK_meas_lt.le
          _ = ENNReal.ofReal ((η₀ + C) * η₀) := (ENNReal.ofReal_mul (by positivity)).symm
      have htotal_lt : measurableMapEDist μ e qS.1 fS.1 < ENNReal.ofReal ε := by
        change (∫⁻ t, ge t ∂μ) < ENNReal.ofReal ε
        have hsplit1 : (∫⁻ t, ge t ∂μ) = (∫⁻ t in R, ge t ∂μ) + ∫⁻ t in Rᶜ, ge t ∂μ :=
          (lintegral_add_compl ge hR_meas).symm
        have hsplit2 : (∫⁻ t in Rᶜ, ge t ∂μ) =
            (∫⁻ t in Rᶜ ∩ K, ge t ∂μ) + ∫⁻ t in Rᶜ \ K, ge t ∂μ := by
          have h := (lintegral_add_compl (μ := μ.restrict Rᶜ) ge hK_closed.measurableSet).symm
          rw [Measure.restrict_restrict hK_closed.measurableSet, inter_comm K Rᶜ,
            Measure.restrict_restrict hK_closed.measurableSet.compl, inter_comm Kᶜ Rᶜ,
            ← Set.sdiff_eq] at h
          exact h
        rw [hsplit1, hsplit2]
        have hsum_le : (∫⁻ t in R, ge t ∂μ) +
            ((∫⁻ t in Rᶜ ∩ K, ge t ∂μ) + ∫⁻ t in Rᶜ \ K, ge t ∂μ) ≤
            ENNReal.ofReal (2 * (η₀ + C) * η₀ + ε / 2) := by
          calc
            _ ≤ ENNReal.ofReal ((η₀ + C) * η₀) +
                (ENNReal.ofReal (ε / 2) + ENNReal.ofReal ((η₀ + C) * η₀)) := by gcongr
            _ = ENNReal.ofReal (2 * (η₀ + C) * η₀ + ε / 2) := by
              have hp1 : 0 ≤ (η₀ + C) * η₀ := by positivity
              have hp2 : 0 ≤ ε / 2 := by positivity
              rw [← ENNReal.ofReal_add hp2 hp1, ← ENNReal.ofReal_add hp1 (add_nonneg hp2 hp1)]
              congr 1; ring
        exact hsum_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))
      rw [← ofReal_measurableMapDist μ he qS fS] at htotal_lt
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mp htotal_lt

private lemma topologicalSpace_le_measurableMapMetricSpace (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z} (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    (measurableMapMetricSpaceOfMem μ hd).toUniformSpace.toTopologicalSpace ≤
      (measurableMapMetricSpaceOfMem μ he).toUniformSpace.toTopologicalSpace := by
  rw [TopologicalSpace.le_def]
  intro U hU
  rw [@Metric.isOpen_iff _ (measurableMapMetricSpaceOfMem μ he).toPseudoMetricSpace] at hU
  rw [@Metric.isOpen_iff _ (measurableMapMetricSpaceOfMem μ hd).toPseudoMetricSpace]
  intro q hqU
  obtain ⟨ε, hε, hball⟩ := hU q hqU
  obtain ⟨δ, hδ, himp⟩ := exists_pos_measurableMapDist_lt μ hd he q hε
  refine ⟨δ, hδ, fun f hf ↦ hball ?_⟩
  change measurableMapDist μ d f q < δ at hf; change measurableMapDist μ e f q < ε
  rw [measurableMapDist_comm] at hf ⊢; exact himp f hf

/-- **Lusin topology invariance of measurable map spaces**: for any Polish space `Q` with a Borel
probability measure `μ` and any `d, e ∈ ℭ`, the metrics `measurableMapDist μ d` and
`measurableMapDist μ e` induce the same topology on `MeasurableMapSpace Q μ Z ℭ`. -/
theorem measurableMapMetricSpace_eq_topologicalSpace (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z} (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    (measurableMapMetricSpaceOfMem μ hd).toUniformSpace.toTopologicalSpace =
      (measurableMapMetricSpaceOfMem μ he).toUniformSpace.toTopologicalSpace :=
  le_antisymm (topologicalSpace_le_measurableMapMetricSpace μ hd he)
    (topologicalSpace_le_measurableMapMetricSpace μ he hd)

/-- Canonical topology on `MeasurableMapSpace Q μ Z ℭ` over a Polish probability space `(Q, μ)`,
independent of the representative `d ∈ ℭ`. -/
noncomputable instance instTopologicalSpaceMeasurableMapSpace (μ : Measure Q)
    [IsProbabilityMeasure μ] (ℭ : CompatibleMetric.FiniteDistClass Z) :
    TopologicalSpace (MeasurableMapSpace Q μ Z ℭ) :=
  (measurableMapMetricSpaceOfMem μ ℭ.nonempty.some_mem).toUniformSpace.toTopologicalSpace

/-- Metrizability of `MeasurableMapSpace Q μ Z ℭ` over a Polish probability space `(Q, μ)`. -/
instance instMetrizableSpaceMeasurableMapSpace (μ : Measure Q) [IsProbabilityMeasure μ]
    (ℭ : CompatibleMetric.FiniteDistClass Z) : MetrizableSpace (MeasurableMapSpace Q μ Z ℭ) :=
  let _ : MetricSpace (MeasurableMapSpace Q μ Z ℭ) :=
    measurableMapMetricSpaceOfMem μ ℭ.nonempty.some_mem
  inferInstance

/-- Compatible metric $\mathcal{C}(d) \in \mathrm{Met}(\mathcal{C}(Z, \mathfrak{C}))$ induced by
`d ∈ ℭ` over a Polish probability space `(Q, μ)`. -/
noncomputable def measurableMapCompatibleMetric (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ) :
    CompatibleMetric (MeasurableMapSpace Q μ Z ℭ) :=
  CompatibleMetric.ofMetricSpace (measurableMapMetricSpaceOfMem μ hd)
    (measurableMapMetricSpace_eq_topologicalSpace μ hd ℭ.nonempty.some_mem)

/-- Pointwise evaluation of `measurableMapCompatibleMetric`. -/
@[simp, grind =]
lemma measurableMapCompatibleMetric_apply (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (f g : MeasurableMapSpace Q μ Z ℭ) :
    measurableMapCompatibleMetric μ hd f g = measurableMapDist μ d f g := rfl

/-- Constant maps form a topological embedding $I_Z \colon Z \to \mathcal{C}(Z, \mathfrak{C})$. -/
theorem isEmbedding_measurableMapEmb (μ : Measure Q) [IsProbabilityMeasure μ]
    (ℭ : CompatibleMetric.FiniteDistClass Z) : IsEmbedding (measurableMapEmb Q μ ℭ) := by
  obtain ⟨d, hd⟩ := ℭ.nonempty
  let _ : MetricSpace Z := d.toMetricSpace
  let _ : MetricSpace (MeasurableMapSpace Q μ Z ℭ) :=
    (measurableMapCompatibleMetric μ hd).toMetricSpace
  exact (Isometry.of_dist_eq fun x y ↦ measurableMapDist_emb μ ℭ d x y).isEmbedding

/-- Supremum extended distance identity $\mathcal{D}(\mathcal{C}(d), \mathcal{C}(e)) =
\mathcal{D}(d, e)$ in `CompatibleMetric (MeasurableMapSpace Q μ Z ℭ)`. -/
theorem edist_measurableMapCompatibleMetric (μ : Measure Q) [IsProbabilityMeasure μ]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z} (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    edist (measurableMapCompatibleMetric μ hd) (measurableMapCompatibleMetric μ he) =
      edist d e := by
  rw [← iSup_edist_measurableMapDist μ hd he, CompatibleMetric.edist_eq_supEDist,
    CompatibleMetric.supEDist_def, iSup_prod]
  simp_rw [edist_dist, Real.dist_eq, measurableMapCompatibleMetric_apply]

/-- The metric-extension operator `d ↦ measurableMapCompatibleMetric μ d.2` on `ℭ` is an isometry.
-/
theorem isometry_measurableMapCompatibleMetric (μ : Measure Q) [IsProbabilityMeasure μ]
    (ℭ : CompatibleMetric.FiniteDistClass Z) :
    Isometry (fun d : ℭ ↦ measurableMapCompatibleMetric (Q := Q) μ (Z := Z) d.2) := fun d e ↦
  edist_measurableMapCompatibleMetric μ d.2 e.2

end MetricAndTopology

end PolishDomain

/-! ### 5. The dyadic probability measure on $\mathbb{N}$ and the concrete sequence space -/

section DyadicModel

/-- The dyadic probability measure $\Psi = \sum_{s \in \mathbb{N}} 2^{-(s+1)} \delta_s$ on `ℕ`. -/
noncomputable def dyadicProbMeasure : Measure ℕ :=
  Measure.sum fun s : ℕ ↦ ((1 : ℝ≥0∞) / 2 ^ (s + 1)) • Measure.dirac s

/-- Definitional unfolding of `dyadicProbMeasure`. -/
lemma dyadicProbMeasure_def :
    dyadicProbMeasure = Measure.sum fun s : ℕ ↦ ((1 : ℝ≥0∞) / 2 ^ (s + 1)) • Measure.dirac s := rfl

/-- Mass of a singleton `{s}` under `dyadicProbMeasure` equals `1 / 2 ^ (s + 1)`. -/
@[simp, grind =]
theorem dyadicProbMeasure_singleton (s : ℕ) : dyadicProbMeasure {s} = 1 / 2 ^ (s + 1) := by
  rw [dyadicProbMeasure_def, Measure.sum_apply _ (measurableSet_singleton s)]
  have hterm : ∀ i : ℕ, (((1 : ℝ≥0∞) / 2 ^ (i + 1)) • Measure.dirac i) {s} =
      if i = s then 1 / 2 ^ (s + 1) else 0 := fun i ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' i (measurableSet_singleton s)]
    by_cases his : i = s
    · subst his; simp
    · simp [his]
  simp_rw [hterm, tsum_ite_eq]

/-- Every singleton `{s}` has strictly positive `dyadicProbMeasure` mass. -/
theorem dyadicProbMeasure_singleton_ne_zero (s : ℕ) : dyadicProbMeasure {s} ≠ 0 := by
  rw [dyadicProbMeasure_singleton]
  exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.pow_ne_top ENNReal.ofNat_ne_top⟩

/-- Lebesgue integral against `dyadicProbMeasure` equals $\sum_{s \in \mathbb{N}} h(s) / 2^{s+1}$.
-/
@[simp]
theorem lintegral_dyadicProbMeasure (h : ℕ → ℝ≥0∞) :
    ∫⁻ s, h s ∂dyadicProbMeasure = ∑' s : ℕ, h s / 2 ^ (s + 1) := by
  rw [dyadicProbMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun s ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' s (measurable_of_countable h), smul_eq_mul,
    div_eq_mul_inv, one_mul, div_eq_mul_inv, mul_comm]

private lemma tsum_one_div_two_pow_succ : (∑' s : ℕ, (1 : ℝ≥0∞) / 2 ^ (s + 1)) = 1 := by
  have hsum : HasSum (fun s : ℕ ↦ (1 / 2 : ℝ) / 2 ^ s) 1 := hasSum_geometric_two' 1
  have heq : ∀ s : ℕ, (1 : ℝ≥0∞) / 2 ^ (s + 1) = ENNReal.ofReal ((1 / 2 : ℝ) / 2 ^ s) := fun s ↦ by
    have hreal : (1 / 2 : ℝ) / 2 ^ s = 1 / 2 ^ (s + 1) := by rw [div_div, ← pow_succ']
    rw [hreal, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

/-- `dyadicProbMeasure` is a Borel probability measure on `ℕ`. -/
instance instIsProbabilityMeasureDyadicProbMeasure : IsProbabilityMeasure dyadicProbMeasure where
  measure_univ := by rw [← lintegral_one, lintegral_dyadicProbMeasure, tsum_one_div_two_pow_succ]

/-- Almost everywhere equality with respect to `dyadicProbMeasure` coincides with pointwise
equality. -/
@[simp]
theorem ae_eq_dyadicProbMeasure_iff {α : Type*} {f g : ℕ → α} :
    f =ᵐ[dyadicProbMeasure] g ↔ f = g := by
  refine ⟨fun h ↦ funext fun s ↦ ?_, fun h ↦ h ▸ EventuallyEq.rfl⟩
  by_contra hne
  have h0 : dyadicProbMeasure {t : ℕ | f t ≠ g t} = 0 := ae_iff.mp h
  have hle : dyadicProbMeasure {s} ≤ dyadicProbMeasure {t : ℕ | f t ≠ g t} :=
    measure_mono (singleton_subset_iff.mpr hne)
  exact dyadicProbMeasure_singleton_ne_zero s (le_antisymm (h0 ▸ hle) zero_le)

section SeqSpace

variable {Z : Type*} [TopologicalSpace Z]

variable (Z) in
/-- Concrete dyadic-integrable sequence space $\{f : \mathbb{N} \to Z \mid \sum_s 2^{-(s+1)}
d(f(s), a) < \infty\}$ modelling $\mathcal{C}(Z, \mathfrak{C})$ on $(\mathbb{N}, \Psi)$. -/
def DyadicSeqSpace (ℭ : CompatibleMetric.FiniteDistClass Z) : Type _ :=
  {f : ℕ → Z // ∀ d ∈ (ℭ : Set (CompatibleMetric Z)), ∀ a : Z,
    (∑' s : ℕ, ENNReal.ofReal (d (f s) a) / 2 ^ (s + 1)) < ⊤}

namespace DyadicSeqSpace

instance instCoeFun {ℭ : CompatibleMetric.FiniteDistClass Z} :
    CoeFun (DyadicSeqSpace Z ℭ) (fun _ ↦ ℕ → Z) where coe := Subtype.val

/-- Pointwise evaluation of `DyadicSeqSpace` subtype constructor. -/
@[simp]
lemma coe_mk {ℭ : CompatibleMetric.FiniteDistClass Z} (f : ℕ → Z) (hf) (s : ℕ) :
    ((⟨f, hf⟩ : DyadicSeqSpace Z ℭ) : ℕ → Z) s = f s := rfl

/-- Pointwise extensionality for `DyadicSeqSpace Z ℭ`. -/
@[ext]
lemma ext {ℭ : CompatibleMetric.FiniteDistClass Z} {f g : DyadicSeqSpace Z ℭ}
    (h : ∀ s : ℕ, f s = g s) : f = g := Subtype.ext (funext h)

end DyadicSeqSpace

/-- Extended dyadic series distance $\sum_{s \in \mathbb{N}} 2^{-(s+1)} d(f(s), g(s))$ in `ℝ≥0∞`. -/
noncomputable def dyadicSeqEDist (d : CompatibleMetric Z) (f g : ℕ → Z) : ℝ≥0∞ :=
  ∑' s : ℕ, ENNReal.ofReal (d (f s) (g s)) / 2 ^ (s + 1)

/-- Real-valued dyadic series distance on `DyadicSeqSpace Z ℭ`. -/
noncomputable def dyadicSeqDist {ℭ : CompatibleMetric.FiniteDistClass Z} (d : CompatibleMetric Z)
    (f g : DyadicSeqSpace Z ℭ) : ℝ := (dyadicSeqEDist d f g).toReal

/-- Constant-sequence embedding $I_Z \colon Z \to \text{`DyadicSeqSpace Z ℭ`}$. -/
def dyadicSeqEmb (ℭ : CompatibleMetric.FiniteDistClass Z) (z : Z) : DyadicSeqSpace Z ℭ :=
  ⟨fun _ ↦ z, fun d _ a ↦ by
    have heq : (∑' s : ℕ, ENNReal.ofReal (d z a) / 2 ^ (s + 1)) =
        ∫⁻ _, ENNReal.ofReal (d z a) ∂dyadicProbMeasure := (lintegral_dyadicProbMeasure _).symm
    rw [heq, lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩

/-- Pointwise evaluation of `dyadicSeqEmb`. -/
@[simp, grind =]
lemma dyadicSeqEmb_apply (ℭ : CompatibleMetric.FiniteDistClass Z) (z : Z) (s : ℕ) :
    dyadicSeqEmb ℭ z s = z := rfl

variable (Z) in
/-- Canonical equivalence between `DyadicSeqSpace Z ℭ` and
`MeasurableMapSpace ℕ dyadicProbMeasure Z ℭ`. -/
noncomputable def dyadicSeqEquivMeasurableMapSpace (ℭ : CompatibleMetric.FiniteDistClass Z) :
    DyadicSeqSpace Z ℭ ≃ MeasurableMapSpace ℕ dyadicProbMeasure Z ℭ where
  toFun f := ⟨MeasurableMapQuot.mk dyadicProbMeasure (BorelMap.ofContinuous
    (continuous_of_discreteTopology (f := (f : ℕ → Z)))), fun d hd a ↦ by
    simpa [measurableMapQuotConst_def, borelMapEDist, lintegral_dyadicProbMeasure] using f.2 d hd a⟩
  invFun q := ⟨Quotient.lift (fun f : BorelMap ℕ Z ↦ (f : ℕ → Z))
    (fun _ _ h ↦ ae_eq_dyadicProbMeasure_iff.mp h) q.1, by
    rcases q with ⟨q₁, hq₁⟩
    induction q₁ using Quotient.inductionOn with
    | h f₀ =>
      intro d hd a
      have hq' : measurableMapEDist dyadicProbMeasure d
          (MeasurableMapQuot.mk dyadicProbMeasure f₀)
          (measurableMapQuotConst ℕ dyadicProbMeasure a) < ⊤ := hq₁ d hd a
      simpa [measurableMapQuotConst_def, borelMapEDist, lintegral_dyadicProbMeasure] using hq'⟩
  left_inv f := by ext s; rfl
  right_inv q := by
    rcases q with ⟨q₁, hq₁⟩
    induction q₁ using Quotient.inductionOn with
    | h f₀ =>
      refine Subtype.ext ?_
      change MeasurableMapQuot.mk dyadicProbMeasure _ = MeasurableMapQuot.mk dyadicProbMeasure f₀
      exact congrArg (MeasurableMapQuot.mk dyadicProbMeasure) (by ext s; rfl)

/-- `dyadicSeqEquivMeasurableMapSpace` intertwines `dyadicSeqEmb` with `measurableMapEmb`. -/
@[simp]
lemma dyadicSeqEquivMeasurableMapSpace_emb (ℭ : CompatibleMetric.FiniteDistClass Z) (z : Z) :
    dyadicSeqEquivMeasurableMapSpace Z ℭ (dyadicSeqEmb ℭ z) =
      measurableMapEmb ℕ dyadicProbMeasure ℭ z := by
  refine Subtype.ext ?_
  rw [measurableMapEmb_coe, measurableMapQuotConst_def]
  exact congrArg (MeasurableMapQuot.mk dyadicProbMeasure) (by ext s; rfl)

/-- `dyadicSeqEquivMeasurableMapSpace` preserves extended distances. -/
@[simp]
lemma measurableMapEDist_dyadicSeqEquiv (ℭ : CompatibleMetric.FiniteDistClass Z)
    (d : CompatibleMetric Z) (f g : DyadicSeqSpace Z ℭ) :
    measurableMapEDist dyadicProbMeasure d (dyadicSeqEquivMeasurableMapSpace Z ℭ f).1
      (dyadicSeqEquivMeasurableMapSpace Z ℭ g).1 = dyadicSeqEDist d f g := by
  change borelMapEDist dyadicProbMeasure d _ _ = _; simp [borelMapEDist, dyadicSeqEDist]

/-- `dyadicSeqEquivMeasurableMapSpace` preserves real-valued distances. -/
@[simp]
lemma measurableMapDist_dyadicSeqEquiv (ℭ : CompatibleMetric.FiniteDistClass Z)
    (d : CompatibleMetric Z) (f g : DyadicSeqSpace Z ℭ) :
    measurableMapDist dyadicProbMeasure d (dyadicSeqEquivMeasurableMapSpace Z ℭ f)
      (dyadicSeqEquivMeasurableMapSpace Z ℭ g) = dyadicSeqDist d f g := by
  simp [measurableMapDist, dyadicSeqDist]

/-- Single-basepoint criterion for membership in `DyadicSeqSpace Z ℭ`. -/
theorem mem_dyadicSeqSpace_iff_single {ℭ : CompatibleMetric.FiniteDistClass Z}
    {w : CompatibleMetric Z} (hw : w ∈ ℭ) (a : Z) {f : ℕ → Z} :
    (∀ d ∈ (ℭ : Set (CompatibleMetric Z)), ∀ b : Z,
      (∑' s : ℕ, ENNReal.ofReal (d (f s) b) / 2 ^ (s + 1)) < ⊤) ↔
      (∑' s : ℕ, ENNReal.ofReal (w (f s) a) / 2 ^ (s + 1)) < ⊤ := by
  let fB : BorelMap ℕ Z := BorelMap.ofContinuous (continuous_of_discreteTopology (f := f))
  have h := mem_measurableMapSpace_iff_single (Q := ℕ) (μ := dyadicProbMeasure) hw a
    (f := MeasurableMapQuot.mk dyadicProbMeasure fB)
  simpa [measurableMapQuotConst_def, borelMapEDist, fB, lintegral_dyadicProbMeasure] using h

/-- Bounded-distance sufficient condition for membership in `DyadicSeqSpace Z ℭ`. -/
theorem mem_dyadicSeqSpace_of_forall_le {ℭ : CompatibleMetric.FiniteDistClass Z}
    {w : CompatibleMetric Z} (hw : w ∈ ℭ) {a : Z} {f : ℕ → Z} {M : ℝ}
    (hM : ∀ s : ℕ, w (f s) a ≤ M) :
    ∀ d ∈ (ℭ : Set (CompatibleMetric Z)), ∀ b : Z,
      (∑' s : ℕ, ENNReal.ofReal (d (f s) b) / 2 ^ (s + 1)) < ⊤ := by
  rw [mem_dyadicSeqSpace_iff_single hw a]
  have hle : (∑' s : ℕ, ENNReal.ofReal (w (f s) a) / 2 ^ (s + 1)) ≤ ENNReal.ofReal M := by
    rw [← lintegral_dyadicProbMeasure]
    exact (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (hM s)).trans_eq (by simp)
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- Real summability of `s ↦ d (f s) (g s) / 2 ^ (s + 1)` for `f, g : DyadicSeqSpace Z ℭ`. -/
theorem summable_dyadicSeqDist_term {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d : CompatibleMetric Z} (hd : d ∈ ℭ) (f g : DyadicSeqSpace Z ℭ) :
    Summable (fun s : ℕ ↦ d (f s) (g s) / 2 ^ (s + 1)) := by
  have hfin : dyadicSeqEDist d f g ≠ ⊤ := by
    rw [← measurableMapEDist_dyadicSeqEquiv]
    exact (measurableMapEDist_lt_top dyadicProbMeasure hd _ _).ne
  have hnn : ∀ s : ℕ, 0 ≤ d (f s) (g s) / 2 ^ (s + 1) :=
    fun s ↦ div_nonneg (d.dist_nonneg _ _) (by positivity)
  refine summable_of_sum_le hnn (c := (dyadicSeqEDist d f g).toReal) fun F ↦ ?_
  have hsum_le : ENNReal.ofReal (∑ s ∈ F, d (f s) (g s) / 2 ^ (s + 1)) ≤ dyadicSeqEDist d f g := by
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hnn s]
    have hterm : ∀ s : ℕ, ENNReal.ofReal (d (f s) (g s) / 2 ^ (s + 1)) =
        ENNReal.ofReal (d (f s) (g s)) / 2 ^ (s + 1) := fun s ↦ by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le,
        ENNReal.ofReal_ofNat]
    simp_rw [hterm]; exact _root_.sum_le_tsum F
  have htr := ENNReal.toReal_mono hfin hsum_le
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ ↦ hnn s)] at htr

/-- Real `tsum` formula for `dyadicSeqDist d f g`. -/
theorem dyadicSeqDist_eq_tsum {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d : CompatibleMetric Z} (hd : d ∈ ℭ) (f g : DyadicSeqSpace Z ℭ) :
    dyadicSeqDist d f g = ∑' s : ℕ, d (f s) (g s) / 2 ^ (s + 1) := by
  have hs := summable_dyadicSeqDist_term hd f g
  have hnn : ∀ s : ℕ, 0 ≤ d (f s) (g s) / 2 ^ (s + 1) :=
    fun s ↦ div_nonneg (d.dist_nonneg _ _) (by positivity)
  have heq : dyadicSeqEDist d f g = ENNReal.ofReal (∑' s : ℕ, d (f s) (g s) / 2 ^ (s + 1)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hs, dyadicSeqEDist]
    refine tsum_congr fun s ↦ ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le,
      ENNReal.ofReal_ofNat]
  rw [dyadicSeqDist, heq, ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- Uniform pointwise bound `d (f s) (g s) ≤ M` implies `dyadicSeqDist d f g ≤ M`. -/
theorem dyadicSeqDist_le_of_forall_le {ℭ : CompatibleMetric.FiniteDistClass Z}
    (d : CompatibleMetric Z) (f g : DyadicSeqSpace Z ℭ) {M : ℝ} (hM : ∀ s : ℕ, d (f s) (g s) ≤ M) :
    dyadicSeqDist d f g ≤ M := by
  have hM0 : 0 ≤ M := (d.dist_nonneg (f 0) (g 0)).trans (hM 0)
  have hle : dyadicSeqEDist d f g ≤ ENNReal.ofReal M := by
    rw [dyadicSeqEDist, ← lintegral_dyadicProbMeasure]
    exact (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (hM s)).trans_eq (by simp)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hM0] at htr

/-- Single-coordinate lower bound `d (f N) (g N) ≤ 2 ^ (N + 1) * dyadicSeqDist d f g`. -/
theorem dist_term_le_two_pow_mul_dyadicSeqDist {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d : CompatibleMetric Z} (hd : d ∈ ℭ) (f g : DyadicSeqSpace Z ℭ) (N : ℕ) :
    d (f N) (g N) ≤ 2 ^ (N + 1) * dyadicSeqDist d f g := by
  have hs := summable_dyadicSeqDist_term hd f g
  have hle : d (f N) (g N) / 2 ^ (N + 1) ≤ dyadicSeqDist d f g := by
    rw [dyadicSeqDist_eq_tsum hd f g]
    exact hs.le_tsum N fun j _ ↦ div_nonneg (d.dist_nonneg _ _) (by positivity)
  rw [mul_comm]; exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (N + 1))).mp hle

end SeqSpace

section MetrizableSeqSpace

variable {Z : Type*} [TopologicalSpace Z] [MetrizableSpace Z]

/-- Canonical topology on `DyadicSeqSpace Z ℭ`, induced along `dyadicSeqEquivMeasurableMapSpace`. -/
noncomputable instance instTopologicalSpaceDyadicSeqSpace
    (ℭ : CompatibleMetric.FiniteDistClass Z) : TopologicalSpace (DyadicSeqSpace Z ℭ) :=
  TopologicalSpace.induced (dyadicSeqEquivMeasurableMapSpace Z ℭ) inferInstance

variable (Z) in
/-- Canonical homeomorphism between `DyadicSeqSpace Z ℭ` and
`MeasurableMapSpace ℕ dyadicProbMeasure Z ℭ`. -/
noncomputable def dyadicSeqHomeomorphMeasurableMapSpace (ℭ : CompatibleMetric.FiniteDistClass Z) :
    DyadicSeqSpace Z ℭ ≃ₜ MeasurableMapSpace ℕ dyadicProbMeasure Z ℭ :=
  (dyadicSeqEquivMeasurableMapSpace Z ℭ).toHomeomorphOfIsInducing ⟨rfl⟩

/-- Metrizability of `DyadicSeqSpace Z ℭ`. -/
instance instMetrizableSpaceDyadicSeqSpace (ℭ : CompatibleMetric.FiniteDistClass Z) :
    MetrizableSpace (DyadicSeqSpace Z ℭ) :=
  (dyadicSeqHomeomorphMeasurableMapSpace Z ℭ).isEmbedding.metrizableSpace

/-- Compatible metric on `DyadicSeqSpace Z ℭ` induced by `d ∈ ℭ`, with pointwise formula
`dyadicSeqDist d`. -/
noncomputable def dyadicSeqCompatibleMetric {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d : CompatibleMetric Z} (hd : d ∈ ℭ) : CompatibleMetric (DyadicSeqSpace Z ℭ) :=
  PaperLib.Topology.IsEmbedding.comapCompatibleMetric
    (dyadicSeqHomeomorphMeasurableMapSpace Z ℭ).isEmbedding
    (measurableMapCompatibleMetric dyadicProbMeasure (Z := Z) hd)

/-- Pointwise evaluation of `dyadicSeqCompatibleMetric`. -/
@[simp, grind =]
lemma dyadicSeqCompatibleMetric_apply {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d : CompatibleMetric Z} (hd : d ∈ ℭ) (f g : DyadicSeqSpace Z ℭ) :
    dyadicSeqCompatibleMetric hd f g = dyadicSeqDist d f g := by
  rw [dyadicSeqCompatibleMetric, PaperLib.Topology.IsEmbedding.comapCompatibleMetric_apply,
    measurableMapCompatibleMetric_apply]
  exact measurableMapDist_dyadicSeqEquiv ℭ d f g

/-- Constant-sequence embedding `dyadicSeqEmb ℭ` is a topological embedding. -/
theorem isEmbedding_dyadicSeqEmb (ℭ : CompatibleMetric.FiniteDistClass Z) :
    IsEmbedding (dyadicSeqEmb (Z := Z) ℭ) := by
  have hcomp : (dyadicSeqHomeomorphMeasurableMapSpace Z ℭ) ∘ dyadicSeqEmb ℭ =
      measurableMapEmb ℕ dyadicProbMeasure ℭ := funext (dyadicSeqEquivMeasurableMapSpace_emb ℭ)
  exact (dyadicSeqHomeomorphMeasurableMapSpace Z ℭ).isEmbedding.of_comp_iff.mp
    (hcomp.symm ▸ isEmbedding_measurableMapEmb dyadicProbMeasure ℭ)

/-- Isometric property of `dyadicSeqEmb` with respect to `dyadicSeqCompatibleMetric`. -/
theorem dyadicSeqCompatibleMetric_emb {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d : CompatibleMetric Z} (hd : d ∈ ℭ) (x y : Z) :
    dyadicSeqCompatibleMetric hd (dyadicSeqEmb ℭ x) (dyadicSeqEmb ℭ y) = d x y := by
  rw [dyadicSeqCompatibleMetric_apply, ← measurableMapDist_dyadicSeqEquiv,
    dyadicSeqEquivMeasurableMapSpace_emb, dyadicSeqEquivMeasurableMapSpace_emb,
    measurableMapDist_emb]

/-- Supremum extended distance identity on `DyadicSeqSpace Z ℭ`. -/
theorem edist_dyadicSeqCompatibleMetric {ℭ : CompatibleMetric.FiniteDistClass Z}
    {d e : CompatibleMetric Z} (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    edist (dyadicSeqCompatibleMetric hd) (dyadicSeqCompatibleMetric he) = edist d e := by
  let ev := dyadicSeqEquivMeasurableMapSpace Z ℭ
  rw [← edist_measurableMapCompatibleMetric (Q := ℕ) dyadicProbMeasure hd he,
    CompatibleMetric.edist_eq_supEDist, CompatibleMetric.edist_eq_supEDist,
    CompatibleMetric.supEDist_def, CompatibleMetric.supEDist_def,
    ← Equiv.iSup_comp (e := Equiv.prodCongr ev ev)]
  simp [ev, dyadicSeqCompatibleMetric_apply]

/-- The metric-extension map `d ↦ dyadicSeqCompatibleMetric d.2` on `ℭ` is an isometry. -/
theorem isometry_dyadicSeqCompatibleMetric (ℭ : CompatibleMetric.FiniteDistClass Z) :
    Isometry (fun d : ℭ ↦ dyadicSeqCompatibleMetric (Z := Z) d.2) := fun d e ↦
  edist_dyadicSeqCompatibleMetric d.2 e.2

end MetrizableSeqSpace

end DyadicModel

end Papers.arxiv_2407_03030
