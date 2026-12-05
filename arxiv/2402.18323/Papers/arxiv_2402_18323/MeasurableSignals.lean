module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2402_18323.ControlSpace

/-!
# Space of Measurable Control Signals and Segmentation Algebra

This module formalizes the space $\mathcal{U}_M$ of finite-duration measurable control signals
$\bar u : [0, T) \to U$ modulo Lebesgue null sets, its correspondence with Borel-measurable raw
signals, and its concatenation, segmentation, and prefix tree-order algebra under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2402.18323».MeasurableSignal`: finite-duration measurable signals
  $\bar u : [0, T) \to U$ modulo Lebesgue almost-everywhere equality on $[0, T)$.
- `Papers.«arxiv-2402.18323».MeasurableSignal.aestronglyMeasurable_Ico_iff_aemeasurable`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.ofRawSignal`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.exists_measurable_rawSignal`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.ofRawSignal_eq_iff`: exact equivalence between
  `MeasurableSignal U` and Borel-measurable functions $[0, T) \to U$ modulo Lebesgue null sets for
  second-countable pseudometrizable Borel spaces $U$.
- `Papers.«arxiv-2402.18323».MeasurableSignal.empty`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.const`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.take`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.drop`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.append`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.IsPrefix`,
  `Papers.«arxiv-2402.18323».MeasurableSignal.IsStrictPrefix`: algebraic and tree-order operations
  on $\mathcal{U}_M$, segmentation uniqueness, and extensiveness.

## Source correspondence

- `main.tex` (`arXiv:2402.18323v1`):
  - Definition `\label{def:PathSpaceBasics}` (lines 571–593), Proposition
    `\label{prop:UU_Mclosedunder}` (lines 596–613), and Remark `\label{rem:Basics}`
    (lines 615–630): `MeasurableSignal`, `MeasurableSignal.empty`, `MeasurableSignal.const`,
    `MeasurableSignal.take`, `MeasurableSignal.drop`, `MeasurableSignal.append`,
    `MeasurableSignal.IsPrefix`, `MeasurableSignal.IsStrictPrefix`,
    `MeasurableSignal.exists_strictPrefix`, `MeasurableSignal.isStrictPrefix_tree`,
    `MeasurableSignal.isStrictPrefix_append_left`, `MeasurableSignal.take_append_left`,
    `MeasurableSignal.drop_append_left`, `MeasurableSignal.take_append_drop`,
    `MeasurableSignal.eq_take_and_eq_drop_of_append`.

-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_18323

/-! ### Finite-duration measurable signals and segmentation algebra -/

/-- A finite-duration measurable control signal $\bar u : [0, T) \to U$ of duration
$T \in \mathbb{R}_{\ge 0}$, represented modulo Lebesgue null sets on $[0, T)$ via `AEEqFun`. -/
structure MeasurableSignal (U : Type*) [TopologicalSpace U] where
  /-- Duration $|\bar u| \in \mathbb{R}_{\ge 0}$ of the control signal. -/
  duration : ℝ≥0
  /-- Equivalence class of Lebesgue-almost-everywhere strongly measurable functions on
  $[0, |\bar u|)$ valued in $U$. -/
  toAEEqFun : ℝ →ₘ[volume.restrict (Set.Ico (0 : ℝ) duration)] U

namespace MeasurableSignal

section Algebra

variable {U : Type*} [TopologicalSpace U]

/-- Two measurable signals are equal iff their durations agree and their representatives agree
Lebesgue-almost-everywhere on $[0, |\bar u_1|)$. -/
theorem ext_iff {u₁ u₂ : MeasurableSignal U} :
    u₁ = u₂ ↔ u₁.duration = u₂.duration ∧
      ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) u₁.duration),
        (u₁.toAEEqFun : ℝ → U) t = (u₂.toAEEqFun : ℝ → U) t := by
  constructor
  · rintro rfl
    exact ⟨rfl, Eventually.of_forall fun _ ↦ rfl⟩
  · rintro ⟨hd, hae⟩
    rcases u₁ with ⟨T₁, f₁⟩
    rcases u₂ with ⟨T₂, f₂⟩
    dsimp only at hd hae
    subst hd
    congr 1
    exact AEEqFun.ext hae

/-- Extensionality for measurable signals from pointwise Lebesgue-a.e. agreement on
$[0, |\bar u_1|)$. -/
theorem ext_ae {u₁ u₂ : MeasurableSignal U} (hd : u₁.duration = u₂.duration)
    (hae : ∀ᵐ t ∂volume, t ∈ Set.Ico (0 : ℝ) u₁.duration →
      (u₁.toAEEqFun : ℝ → U) t = (u₂.toAEEqFun : ℝ → U) t) :
    u₁ = u₂ :=
  ext_iff.2 ⟨hd, (ae_restrict_iff' measurableSet_Ico).2 hae⟩

/-- Construct a `MeasurableSignal U` of duration `T` from an a.e. strongly measurable function
`f : ℝ → U` on `[0, T)`. -/
noncomputable def mkOfAEStronglyMeasurable (T : ℝ≥0) (f : ℝ → U)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) T))) : MeasurableSignal U where
  duration := T
  toAEEqFun := AEEqFun.mk f hf

@[simp]
theorem duration_mkOfAEStronglyMeasurable (T : ℝ≥0) (f : ℝ → U)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) T))) :
    (mkOfAEStronglyMeasurable T f hf).duration = T := by
  rfl

theorem coeFn_mkOfAEStronglyMeasurable (T : ℝ≥0) (f : ℝ → U)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) T))) :
    ∀ᵐ t ∂volume, t ∈ Set.Ico (0 : ℝ) T →
      ((mkOfAEStronglyMeasurable T f hf).toAEEqFun : ℝ → U) t = f t :=
  (ae_restrict_iff' measurableSet_Ico).1 (AEEqFun.coeFn_mk f hf)

/-- For a second-countable pseudometrizable Borel space `U`, strong measurability modulo null sets
on `[0, T)` coincides with Borel measurability modulo null sets. -/
theorem aestronglyMeasurable_Ico_iff_aemeasurable [TopologicalSpace.PseudoMetrizableSpace U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U] (T : ℝ≥0) (f : ℝ → U) :
    AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) T)) ↔
      AEMeasurable f (volume.restrict (Set.Ico (0 : ℝ) T)) :=
  aestronglyMeasurable_iff_aemeasurable

/-- Construct a `MeasurableSignal U` from a Borel a.e.-measurable function `f : ℝ → U` on `[0, T)`
when `U` is a second-countable pseudometrizable Borel space. -/
noncomputable def mkOfAEMeasurable [TopologicalSpace.PseudoMetrizableSpace U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U] (T : ℝ≥0) (f : ℝ → U)
    (hf : AEMeasurable f (volume.restrict (Set.Ico (0 : ℝ) T))) : MeasurableSignal U :=
  mkOfAEStronglyMeasurable T f ((aestronglyMeasurable_Ico_iff_aemeasurable T f).2 hf)

@[simp]
theorem duration_mkOfAEMeasurable [TopologicalSpace.PseudoMetrizableSpace U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U] (T : ℝ≥0) (f : ℝ → U)
    (hf : AEMeasurable f (volume.restrict (Set.Ico (0 : ℝ) T))) :
    (mkOfAEMeasurable T f hf).duration = T := by
  rfl

theorem coeFn_mkOfAEMeasurable [TopologicalSpace.PseudoMetrizableSpace U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U] (T : ℝ≥0) (f : ℝ → U)
    (hf : AEMeasurable f (volume.restrict (Set.Ico (0 : ℝ) T))) :
    ∀ᵐ t ∂volume, t ∈ Set.Ico (0 : ℝ) T →
      ((mkOfAEMeasurable T f hf).toAEEqFun : ℝ → U) t = f t :=
  coeFn_mkOfAEStronglyMeasurable T f ((aestronglyMeasurable_Ico_iff_aemeasurable T f).2 hf)

omit [TopologicalSpace U] in
private noncomputable def rawSignalExt [Nonempty U] (u : RawSignal U) : ℝ → U := by
  classical
  exact fun t ↦ if ht : t ∈ Set.Ico (0 : ℝ) u.duration then u.toFun ⟨t, ht⟩
    else Classical.arbitrary U

omit [TopologicalSpace U] in
private lemma measurable_rawSignalExt [MeasurableSpace U] [Nonempty U] (u : RawSignal U)
    (hu : Measurable u.toFun) : Measurable (rawSignalExt u) := by
  classical
  refine Measurable.dite (s := Set.Ico (0 : ℝ) u.duration)
    (f := fun x ↦ u.toFun x) (g := fun _ ↦ Classical.arbitrary U) hu measurable_const
    measurableSet_Ico

/-- Quotient map sending a Borel-measurable `RawSignal U` on `[0, T)` to its Lebesgue-a.e. class
in `MeasurableSignal U`. -/
noncomputable def ofRawSignal [TopologicalSpace.PseudoMetrizableSpace U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U] [Nonempty U]
    (u : RawSignal U) (hu : Measurable u.toFun) : MeasurableSignal U :=
  mkOfAEMeasurable u.duration (rawSignalExt u) (measurable_rawSignalExt u hu).aemeasurable

@[simp]
theorem duration_ofRawSignal [TopologicalSpace.PseudoMetrizableSpace U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U] [Nonempty U]
    (u : RawSignal U) (hu : Measurable u.toFun) :
    (ofRawSignal u hu).duration = u.duration := by
  rfl

theorem coeFn_ofRawSignal [TopologicalSpace.PseudoMetrizableSpace U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U] [Nonempty U]
    (u : RawSignal U) (hu : Measurable u.toFun) :
    ∀ᵐ t ∂volume, ∀ ht : t ∈ Set.Ico (0 : ℝ) u.duration,
      ((ofRawSignal u hu).toAEEqFun : ℝ → U) t = u.toFun ⟨t, ht⟩ := by
  filter_upwards [coeFn_mkOfAEMeasurable u.duration (rawSignalExt u)
    (measurable_rawSignalExt u hu).aemeasurable] with t ht ht_mem
  rw [ofRawSignal, ht ht_mem, rawSignalExt]
  split_ifs
  rfl

/-- Every `MeasurableSignal U` into a second-countable pseudometrizable Borel space `U` arises
from a genuine Borel-measurable `RawSignal U` on `[0, T)`. -/
theorem exists_measurable_rawSignal [TopologicalSpace.PseudoMetrizableSpace U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U] [Nonempty U]
    (w : MeasurableSignal U) :
    ∃ (u : RawSignal U) (hu : Measurable u.toFun), ofRawSignal u hu = w := by
  have hae : AEMeasurable (w.toAEEqFun : ℝ → U) (volume.restrict (Set.Ico (0 : ℝ) w.duration)) :=
    w.toAEEqFun.aestronglyMeasurable.aemeasurable
  let f : ℝ → U := hae.mk (w.toAEEqFun : ℝ → U)
  let u : RawSignal U := ⟨w.duration, fun t ↦ f t.1⟩
  have hu : Measurable u.toFun := hae.measurable_mk.comp measurable_subtype_coe
  refine ⟨u, hu, ext_ae rfl ?_⟩
  have h1 := coeFn_ofRawSignal u hu
  have h2 := (ae_restrict_iff' measurableSet_Ico).1 hae.ae_eq_mk
  filter_upwards [h1, h2] with t ht1 ht2 ht_mem
  rw [ht1 ht_mem, ht2 ht_mem]

/-- Two Borel-measurable raw signals induce the same `MeasurableSignal U` iff their durations agree
and they agree Lebesgue-almost-everywhere on `[0, T)`. -/
theorem ofRawSignal_eq_iff [TopologicalSpace.PseudoMetrizableSpace U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U] [Nonempty U]
    {u₁ u₂ : RawSignal U} (hu₁ : Measurable u₁.toFun) (hu₂ : Measurable u₂.toFun) :
    ofRawSignal u₁ hu₁ = ofRawSignal u₂ hu₂ ↔
      ∃ hd : u₁.duration = u₂.duration,
        ∀ᵐ t ∂volume, ∀ ht : t ∈ Set.Ico (0 : ℝ) u₁.duration,
          u₁.toFun ⟨t, ht⟩ = u₂.toFun ⟨t, hd ▸ ht⟩ := by
  rcases u₁ with ⟨T₁, f₁⟩
  rcases u₂ with ⟨T₂, f₂⟩
  constructor
  · intro heq
    have hd : T₁ = T₂ := congrArg duration heq
    refine ⟨hd, ?_⟩
    subst hd
    have hae := (ae_restrict_iff' measurableSet_Ico).1 (ext_iff.1 heq).2
    filter_upwards [coeFn_ofRawSignal ⟨T₁, f₁⟩ hu₁, coeFn_ofRawSignal ⟨T₁, f₂⟩ hu₂, hae] with
      t ht1 ht2 hteq ht_mem
    rw [← ht1 ht_mem, ← ht2 ht_mem, hteq ht_mem]
  · rintro ⟨hd, hae⟩
    dsimp only at hd
    subst hd
    refine ext_ae rfl ?_
    filter_upwards [coeFn_ofRawSignal ⟨T₁, f₁⟩ hu₁, coeFn_ofRawSignal ⟨T₁, f₂⟩ hu₂, hae] with
      t ht1 ht2 hteq ht_mem
    rw [ht1 ht_mem, ht2 ht_mem, hteq ht_mem]

private lemma quasiMeasurePreserving_add_left_restrict (c : ℝ) {A B : Set ℝ}
    (hAB : Set.MapsTo (c + ·) A B) :
    MeasureTheory.QuasiMeasurePreserving (c + ·) (volume.restrict A) (volume.restrict B) where
  aemeasurable := (measurable_const_add c).aemeasurable
  absolutelyContinuous := Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ by
    rw [Measure.map_apply (measurable_const_add c) hs,
      Measure.restrict_apply ((measurable_const_add c) hs)]
    have hsub : (c + ·) ⁻¹' s ∩ A ⊆ (c + ·) ⁻¹' (s ∩ B) :=
      fun x ⟨hxs, hxA⟩ ↦ ⟨hxs, hAB hxA⟩
    refine measure_mono_null hsub ?_
    have hzero' : volume (s ∩ B) = 0 := by
      simpa [Measure.restrict_apply hs] using hzero
    exact (measurePreserving_add_left volume c).preimage_null hzero'

private lemma ae_add_left_of_ae {c : ℝ} {A B : Set ℝ} (hAB : Set.MapsTo (c + ·) A B)
    {P : ℝ → Prop} (hP : ∀ᵐ x ∂volume, x ∈ B → P x) :
    ∀ᵐ s ∂volume, s ∈ A → P (c + s) := by
  have hshift : ∀ᵐ s ∂volume, c + s ∈ B → P (c + s) :=
    (measurePreserving_add_left volume c).quasiMeasurePreserving.ae hP
  filter_upwards [hshift] with s hs hsA using hs (hAB hsA)

/-- The empty measurable control signal $\varnothing$ of duration `0`. -/
noncomputable def empty [Nonempty U] : MeasurableSignal U :=
  mkOfAEStronglyMeasurable 0 (fun _ ↦ Classical.arbitrary U) aestronglyMeasurable_const

@[simp]
theorem duration_empty [Nonempty U] : (empty : MeasurableSignal U).duration = 0 := by
  rfl

/-- Any measurable signal of duration `0` equals `empty`. -/
theorem eq_empty_of_duration_eq_zero [Nonempty U] {u : MeasurableSignal U}
    (h : u.duration = 0) : u = empty := by
  refine ext_ae h ?_
  refine Eventually.of_forall fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (Set.mem_Ico.1 ht).1
  have ht1 : t < 0 := by simpa [h] using (Set.mem_Ico.1 ht).2
  exact False.elim (not_lt.2 ht0 ht1)

@[simp]
theorem duration_eq_zero_iff [Nonempty U] {u : MeasurableSignal U} :
    u.duration = 0 ↔ u = empty :=
  ⟨eq_empty_of_duration_eq_zero, fun h ↦ h ▸ duration_empty⟩

/-- Constant measurable control signal on `[0, T)` taking value `u₀`. -/
noncomputable def const (u₀ : U) (T : ℝ≥0) : MeasurableSignal U :=
  mkOfAEStronglyMeasurable T (fun _ ↦ u₀) aestronglyMeasurable_const

@[simp]
theorem duration_const (u₀ : U) (T : ℝ≥0) : (const u₀ T).duration = T := by
  rfl

theorem coeFn_const (u₀ : U) (T : ℝ≥0) :
    ∀ᵐ t ∂volume, t ∈ Set.Ico (0 : ℝ) T → ((const u₀ T).toAEEqFun : ℝ → U) t = u₀ :=
  coeFn_mkOfAEStronglyMeasurable T (fun _ ↦ u₀) aestronglyMeasurable_const

@[simp]
theorem const_zero [Nonempty U] (u₀ : U) : const u₀ 0 = empty :=
  eq_empty_of_duration_eq_zero (duration_const u₀ 0)

/-- Initial restriction $\bar u_{< t} = \bar u \!\restriction\! [0, t)$ of duration
$\min(t, |\bar u|)$. -/
noncomputable def take (u : MeasurableSignal U) (t : ℝ≥0) : MeasurableSignal U :=
  mkOfAEStronglyMeasurable (min t u.duration) (u.toAEEqFun : ℝ → U)
    (u.toAEEqFun.aestronglyMeasurable.mono_measure (Measure.restrict_mono
      (Set.Ico_subset_Ico_right (NNReal.coe_le_coe.2 (min_le_right t u.duration))) le_rfl))

@[simp]
theorem duration_take (u : MeasurableSignal U) (t : ℝ≥0) :
    (u.take t).duration = min t u.duration := by
  rfl

theorem coeFn_take (u : MeasurableSignal U) (t : ℝ≥0) :
    ∀ᵐ s ∂volume, s ∈ Set.Ico (0 : ℝ) ((min t u.duration : ℝ≥0) : ℝ) →
      ((u.take t).toAEEqFun : ℝ → U) s = (u.toAEEqFun : ℝ → U) s :=
  coeFn_mkOfAEStronglyMeasurable (min t u.duration) (u.toAEEqFun : ℝ → U) _

@[simp]
theorem take_zero [Nonempty U] (u : MeasurableSignal U) : u.take 0 = empty :=
  eq_empty_of_duration_eq_zero (by simp)

@[simp]
theorem empty_take [Nonempty U] (t : ℝ≥0) : (empty : MeasurableSignal U).take t = empty :=
  eq_empty_of_duration_eq_zero (by simp)

theorem take_of_ge {u : MeasurableSignal U} {t : ℝ≥0} (ht : u.duration ≤ t) :
    u.take t = u := by
  have hd : (u.take t).duration = u.duration := by simp [min_eq_right ht]
  refine ext_ae hd ?_
  filter_upwards [coeFn_take u t] with s hs hs_mem
  exact hs hs_mem

@[simp]
theorem take_duration (u : MeasurableSignal U) : u.take u.duration = u :=
  take_of_ge le_rfl

@[simp]
theorem take_take (u : MeasurableSignal U) (s t : ℝ≥0) :
    (u.take s).take t = u.take (min t s) := by
  have hd : ((u.take s).take t).duration = (u.take (min t s)).duration := by simp [min_assoc]
  refine ext_ae hd ?_
  filter_upwards [coeFn_take (u.take s) t, coeFn_take u s, coeFn_take u (min t s)] with
    r hr1 hr2 hr3 hr_mem
  have hr_min : r ∈ Set.Ico (0 : ℝ) ((min (min t s) u.duration : ℝ≥0) : ℝ) := by
    simpa [duration_take, min_assoc] using hr_mem
  have hr_s : r ∈ Set.Ico (0 : ℝ) ((min s u.duration : ℝ≥0) : ℝ) :=
    Set.Ico_subset_Ico_right
      (NNReal.coe_le_coe.2 (min_le_min_right u.duration (min_le_right t s))) hr_min
  rw [hr1 hr_mem, hr2 hr_s, hr3 hr_min]

private lemma mapsTo_add_Ico_sub (t T : ℝ≥0) :
    Set.MapsTo ((t : ℝ) + ·) (Set.Ico (0 : ℝ) ((T - t : ℝ≥0) : ℝ)) (Set.Ico (0 : ℝ) T) := by
  intro s hs
  rcases le_or_gt T t with hle | hlt
  · exfalso
    have hzero : ((T - t : ℝ≥0) : ℝ) = 0 := by simp [tsub_eq_zero_of_le hle]
    have hs0 : 0 ≤ s := (Set.mem_Ico.1 hs).1
    have hs1 : s < 0 := hzero ▸ (Set.mem_Ico.1 hs).2
    linarith
  · have hs0 : 0 ≤ s := (Set.mem_Ico.1 hs).1
    have hs1 : s < (T : ℝ) - t := by
      simpa [NNReal.coe_sub hlt.le] using (Set.mem_Ico.1 hs).2
    exact Set.mem_Ico.2 ⟨add_nonneg (NNReal.coe_nonneg t) hs0, by linarith⟩

/-- Final segment $\bar u_{\ge t}$ of duration $|\bar u| - t$, mapping $s \in [0, |\bar u| - t)$
to $\bar u(t + s)$. -/
noncomputable def drop (u : MeasurableSignal U) (t : ℝ≥0) : MeasurableSignal U :=
  mkOfAEStronglyMeasurable (u.duration - t) (fun s ↦ (u.toAEEqFun : ℝ → U) ((t : ℝ) + s))
    (u.toAEEqFun.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add_left_restrict (t : ℝ) (mapsTo_add_Ico_sub t u.duration)))

@[simp]
theorem duration_drop (u : MeasurableSignal U) (t : ℝ≥0) :
    (u.drop t).duration = u.duration - t := by
  rfl

theorem coeFn_drop (u : MeasurableSignal U) (t : ℝ≥0) :
    ∀ᵐ s ∂volume, s ∈ Set.Ico (0 : ℝ) ((u.duration - t : ℝ≥0) : ℝ) →
      ((u.drop t).toAEEqFun : ℝ → U) s = (u.toAEEqFun : ℝ → U) ((t : ℝ) + s) :=
  coeFn_mkOfAEStronglyMeasurable (u.duration - t)
    (fun s ↦ (u.toAEEqFun : ℝ → U) ((t : ℝ) + s)) _

@[simp]
theorem drop_zero (u : MeasurableSignal U) : u.drop 0 = u := by
  have hd : (u.drop 0).duration = u.duration := by simp
  refine ext_ae hd ?_
  filter_upwards [coeFn_drop u 0] with s hs hs_mem
  simpa using hs hs_mem

@[simp]
theorem empty_drop [Nonempty U] (t : ℝ≥0) : (empty : MeasurableSignal U).drop t = empty :=
  eq_empty_of_duration_eq_zero (by simp)

theorem drop_of_ge [Nonempty U] {u : MeasurableSignal U} {t : ℝ≥0} (ht : u.duration ≤ t) :
    u.drop t = empty :=
  eq_empty_of_duration_eq_zero (by simp [tsub_eq_zero_of_le ht])

@[simp]
theorem drop_duration [Nonempty U] (u : MeasurableSignal U) : u.drop u.duration = empty :=
  drop_of_ge le_rfl

private lemma mapsTo_sub_Ico_append (T₁ T₂ : ℝ≥0) :
    Set.MapsTo ((-(T₁ : ℝ)) + ·)
      (Set.Ico (0 : ℝ) ((T₁ + T₂ : ℝ≥0) : ℝ) ∩ (Set.Iio (T₁ : ℝ))ᶜ)
      (Set.Ico (0 : ℝ) T₂) := by
  rintro s ⟨hs_Ico, hs_ge⟩
  have hs1 : (T₁ : ℝ) ≤ s := not_lt.1 hs_ge
  have hs2 : s < (T₁ : ℝ) + T₂ := by simpa [NNReal.coe_add] using (Set.mem_Ico.1 hs_Ico).2
  exact Set.mem_Ico.2 ⟨by linarith, by linarith⟩

private noncomputable def appendFun (u₁ u₂ : MeasurableSignal U) : ℝ → U := by
  classical
  exact (Set.Iio (u₁.duration : ℝ)).piecewise (u₁.toAEEqFun : ℝ → U)
    (fun t ↦ (u₂.toAEEqFun : ℝ → U) (-(u₁.duration : ℝ) + t))

private lemma aestronglyMeasurable_appendFun (u₁ u₂ : MeasurableSignal U) :
    AEStronglyMeasurable (appendFun u₁ u₂)
      (volume.restrict (Set.Ico (0 : ℝ) ((u₁.duration + u₂.duration : ℝ≥0) : ℝ))) := by
  classical
  refine AEStronglyMeasurable.piecewise measurableSet_Iio.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Iio]
    refine u₁.toAEEqFun.aestronglyMeasurable.mono_measure (Measure.restrict_mono ?_ le_rfl)
    rintro t ⟨ht_lt, ht_Ico⟩
    exact Set.mem_Ico.2 ⟨(Set.mem_Ico.1 ht_Ico).1, ht_lt⟩
  · rw [Measure.restrict_restrict measurableSet_Iio.compl, Set.inter_comm]
    exact u₂.toAEEqFun.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add_left_restrict (-(u₁.duration : ℝ))
        (mapsTo_sub_Ico_append u₁.duration u₂.duration))

/-- Concatenation $\bar u_1 \oplus \bar u_2$ of two measurable control signals. -/
noncomputable def append (u₁ u₂ : MeasurableSignal U) : MeasurableSignal U :=
  mkOfAEStronglyMeasurable (u₁.duration + u₂.duration) (appendFun u₁ u₂)
    (aestronglyMeasurable_appendFun u₁ u₂)

@[simp]
theorem duration_append (u₁ u₂ : MeasurableSignal U) :
    (u₁.append u₂).duration = u₁.duration + u₂.duration := by
  rfl

theorem coeFn_append (u₁ u₂ : MeasurableSignal U) :
    ∀ᵐ t ∂volume, t ∈ Set.Ico (0 : ℝ) ((u₁.duration + u₂.duration : ℝ≥0) : ℝ) →
      ((u₁.append u₂).toAEEqFun : ℝ → U) t =
        if t < u₁.duration then (u₁.toAEEqFun : ℝ → U) t
        else (u₂.toAEEqFun : ℝ → U) (t - u₁.duration) := by
  filter_upwards [coeFn_mkOfAEStronglyMeasurable (u₁.duration + u₂.duration)
    (appendFun u₁ u₂) (aestronglyMeasurable_appendFun u₁ u₂)] with t ht ht_mem
  rw [append, ht ht_mem, appendFun]
  by_cases hlt : t < u₁.duration
  · simp [Set.piecewise, hlt]
  · simp [Set.piecewise, hlt, sub_eq_add_neg, add_comm]

@[simp]
theorem empty_append [Nonempty U] (u : MeasurableSignal U) : empty.append u = u := by
  have hd : (empty.append u).duration = u.duration := by simp
  refine ext_ae hd ?_
  filter_upwards [coeFn_append empty u] with t ht ht_mem
  have ht0 : ¬ t < ((empty : MeasurableSignal U).duration : ℝ) := by
    simpa using not_lt.2 (Set.mem_Ico.1 ht_mem).1
  have heq := ht ht_mem
  rw [ite_eq_right_iff.2 fun h ↦ False.elim (ht0 h)] at heq
  simpa using heq

@[simp]
theorem append_empty [Nonempty U] (u : MeasurableSignal U) : u.append empty = u := by
  have hd : (u.append empty).duration = u.duration := by simp
  refine ext_ae hd ?_
  filter_upwards [coeFn_append u empty] with t ht ht_mem
  have ht_lt : t < u.duration := by simpa [hd] using (Set.mem_Ico.1 ht_mem).2
  have heq := ht ht_mem
  rw [ite_eq_left_iff.2 fun h ↦ False.elim (h ht_lt)] at heq
  exact heq

@[simp]
theorem take_append_left (u₁ u₂ : MeasurableSignal U) :
    (u₁.append u₂).take u₁.duration = u₁ := by
  have hd : ((u₁.append u₂).take u₁.duration).duration = u₁.duration := by simp
  refine ext_ae hd ?_
  filter_upwards [coeFn_take (u₁.append u₂) u₁.duration, coeFn_append u₁ u₂] with
    t ht_take ht_app ht_mem
  have ht1 : t < u₁.duration := by simpa [hd] using (Set.mem_Ico.1 ht_mem).2
  have ht_sum : t ∈ Set.Ico (0 : ℝ) ((u₁.duration + u₂.duration : ℝ≥0) : ℝ) := by
    refine Set.mem_Ico.2 ⟨(Set.mem_Ico.1 ht_mem).1, ?_⟩
    rw [NNReal.coe_add]
    have h2 : (0 : ℝ) ≤ u₂.duration := NNReal.coe_nonneg u₂.duration
    linarith
  rw [ht_take ht_mem, ht_app ht_sum, ite_eq_left_iff.2 fun h ↦ False.elim (h ht1)]

@[simp]
theorem drop_append_left (u₁ u₂ : MeasurableSignal U) :
    (u₁.append u₂).drop u₁.duration = u₂ := by
  have hd : ((u₁.append u₂).drop u₁.duration).duration = u₂.duration := by simp
  refine ext_ae hd ?_
  have hshift := ae_add_left_of_ae (c := (u₁.duration : ℝ))
    (A := Set.Ico (0 : ℝ) u₂.duration)
    (B := Set.Ico (0 : ℝ) ((u₁.duration + u₂.duration : ℝ≥0) : ℝ))
    (fun s hs ↦ Set.mem_Ico.2 ⟨add_nonneg (NNReal.coe_nonneg u₁.duration) (Set.mem_Ico.1 hs).1, by
      have hs2 : s < u₂.duration := (Set.mem_Ico.1 hs).2
      rw [NNReal.coe_add]; linarith⟩)
    (coeFn_append u₁ u₂)
  filter_upwards [coeFn_drop (u₁.append u₂) u₁.duration, hshift] with s hs_drop hs_app hs_mem
  have hs_u2 : s ∈ Set.Ico (0 : ℝ) u₂.duration := by simpa [hd] using hs_mem
  have hnot_lt : ¬ (u₁.duration : ℝ) + s < u₁.duration := by
    have hs0 : 0 ≤ s := (Set.mem_Ico.1 hs_u2).1
    linarith
  rw [hs_drop hs_mem, hs_app hs_u2, ite_eq_right_iff.2 fun h ↦ False.elim (hnot_lt h),
    add_sub_cancel_left]

/-- Every measurable control signal decomposes as $\bar u = \bar u_{< t} \oplus \bar u_{\ge t}$. -/
@[simp]
theorem take_append_drop (u : MeasurableSignal U) (t : ℝ≥0) :
    (u.take t).append (u.drop t) = u := by
  have hd : ((u.take t).append (u.drop t)).duration = u.duration := by
    simp only [duration_append, duration_take, duration_drop]
    rcases le_total t u.duration with ht | ht
    · rw [min_eq_left ht, add_tsub_cancel_of_le ht]
    · rw [min_eq_right ht, tsub_eq_zero_of_le ht, add_zero]
  refine ext_ae hd ?_
  have hdrop_shift : ∀ᵐ s ∂volume,
      s ∈ Set.Ico (0 : ℝ) u.duration ∩ (Set.Iio ((u.take t).duration : ℝ))ᶜ →
        ((u.drop t).toAEEqFun : ℝ → U) (s - (u.take t).duration) = (u.toAEEqFun : ℝ → U) s := by
    have hmaps : Set.MapsTo ((-(u.take t).duration : ℝ) + ·)
        (Set.Ico (0 : ℝ) u.duration ∩ (Set.Iio ((u.take t).duration : ℝ))ᶜ)
        (Set.Ico (0 : ℝ) ((u.duration - t : ℝ≥0) : ℝ)) := by
      rintro s ⟨hs_Ico, hs_ge⟩
      have hs_ge' : ((u.take t).duration : ℝ) ≤ s := not_lt.1 hs_ge
      have hs_lt : s < u.duration := (Set.mem_Ico.1 hs_Ico).2
      have ht_lt : t < u.duration := by
        by_contra hnot
        have hmin : (u.take t).duration = u.duration := by simp [min_eq_right (not_lt.1 hnot)]
        rw [hmin] at hs_ge'
        exact not_lt.2 hs_ge' hs_lt
      have htake_eq : (u.take t).duration = t := by simp [min_eq_left ht_lt.le]
      rw [htake_eq] at hs_ge' ⊢
      refine Set.mem_Ico.2 ⟨by linarith, ?_⟩
      rw [NNReal.coe_sub ht_lt.le]
      linarith
    filter_upwards [ae_add_left_of_ae hmaps (coeFn_drop u t)] with s hs hs_mem
    have hs_ge' : ((u.take t).duration : ℝ) ≤ s := not_lt.1 hs_mem.2
    have hs_lt : s < u.duration := (Set.mem_Ico.1 hs_mem.1).2
    have ht_lt : t < u.duration := by
      by_contra hnot
      have hmin : (u.take t).duration = u.duration := by simp [min_eq_right (not_lt.1 hnot)]
      rw [hmin] at hs_ge'
      exact not_lt.2 hs_ge' hs_lt
    have htake_eq : ((u.take t).duration : ℝ) = t := by simp [min_eq_left ht_lt.le]
    have heq := hs hs_mem
    have hsub : -(u.take t).duration + s = s - (u.take t).duration := by ring
    have hadd : (t : ℝ) + (s - (u.take t).duration) = s := by rw [htake_eq]; ring
    rw [hsub, hadd] at heq
    exact heq
  filter_upwards [coeFn_append (u.take t) (u.drop t), coeFn_take u t, hdrop_shift] with
    s hs_app hs_take hs_drop hs_mem
  have hs_u : s ∈ Set.Ico (0 : ℝ) u.duration := by rwa [hd] at hs_mem
  rw [hs_app hs_mem]
  split_ifs with hlt
  · exact hs_take (Set.mem_Ico.2 ⟨(Set.mem_Ico.1 hs_mem).1, hlt⟩)
  · exact hs_drop ⟨hs_u, hlt⟩

/-- Uniqueness of the segmentation $\bar u = \bar u_{< t} \oplus \bar u_{\ge t}$. -/
theorem eq_take_and_eq_drop_of_append {u v₁ v₂ : MeasurableSignal U} {t : ℝ≥0}
    (hv₁ : v₁.duration = t) (h : v₁.append v₂ = u) :
    t ≤ u.duration ∧ v₁ = u.take t ∧ v₂ = u.drop t := by
  subst hv₁
  subst h
  exact ⟨le_self_add, (take_append_left v₁ v₂).symm, (drop_append_left v₁ v₂).symm⟩

/-- Weak prefix relation $\bar u_1 \trianglelefteq \bar u_2$. -/
def IsPrefix (u₁ u₂ : MeasurableSignal U) : Prop :=
  u₁.duration ≤ u₂.duration ∧ u₂.take u₁.duration = u₁

/-- Strict prefix relation $\bar u_1 \lhd \bar u_2$: $|\bar u_1| < |\bar u_2|$ and
$\bar u_2 \!\restriction\! |\bar u_1| = \bar u_1$. -/
def IsStrictPrefix (u₁ u₂ : MeasurableSignal U) : Prop :=
  u₁.duration < u₂.duration ∧ u₂.take u₁.duration = u₁

theorem isPrefix_def (u₁ u₂ : MeasurableSignal U) :
    IsPrefix u₁ u₂ ↔ u₁.duration ≤ u₂.duration ∧ u₂.take u₁.duration = u₁ :=
  Iff.rfl

theorem isStrictPrefix_def (u₁ u₂ : MeasurableSignal U) :
    IsStrictPrefix u₁ u₂ ↔ u₁.duration < u₂.duration ∧ u₂.take u₁.duration = u₁ :=
  Iff.rfl

theorem isPrefix_append_left (u₁ u₂ : MeasurableSignal U) : IsPrefix u₁ (u₁.append u₂) :=
  ⟨le_self_add, take_append_left u₁ u₂⟩

theorem isStrictPrefix_append_left {u₁ u₂ : MeasurableSignal U} (h : 0 < u₂.duration) :
    IsStrictPrefix u₁ (u₁.append u₂) :=
  ⟨lt_add_of_pos_right u₁.duration h, take_append_left u₁ u₂⟩

/-- Extensiveness of $\mathcal{U}_M$: when $U$ is nonempty, every measurable signal admits a strict
extension of duration at least $|\bar u| + 1$. -/
theorem exists_strictPrefix [Nonempty U] (u : MeasurableSignal U) :
    ∃ u₁ : MeasurableSignal U, IsStrictPrefix u u₁ ∧ u.duration + 1 ≤ u₁.duration := by
  let u₀ : U := Classical.arbitrary U
  refine ⟨u.append (const u₀ 1), isStrictPrefix_append_left (by norm_num), ?_⟩
  simp

theorem isStrictPrefix_irrefl (u : MeasurableSignal U) : ¬ IsStrictPrefix u u :=
  fun h ↦ lt_irrefl _ h.1

theorem isStrictPrefix_trans {u₁ u₂ u₃ : MeasurableSignal U}
    (h12 : IsStrictPrefix u₁ u₂) (h23 : IsStrictPrefix u₂ u₃) : IsStrictPrefix u₁ u₃ := by
  refine ⟨h12.1.trans h23.1, ?_⟩
  have htake := congrArg (fun v ↦ v.take u₁.duration) h23.2
  rw [take_take, min_eq_left h12.1.le, h12.2] at htake
  exact htake

/-- Tree-order property of $\lhd$: any two strict prefixes of a common signal `w` are comparable
under $\lhd$ or equal. -/
theorem isStrictPrefix_tree {u₁ u₂ w : MeasurableSignal U}
    (h₁ : IsStrictPrefix u₁ w) (h₂ : IsStrictPrefix u₂ w) :
    IsStrictPrefix u₁ u₂ ∨ u₁ = u₂ ∨ IsStrictPrefix u₂ u₁ := by
  rcases lt_trichotomy u₁.duration u₂.duration with hlt | heq | hgt
  · refine Or.inl ⟨hlt, ?_⟩
    have h := congrArg (fun v ↦ v.take u₁.duration) h₂.2
    rw [take_take, min_eq_left hlt.le, h₁.2] at h
    exact h.symm
  · refine Or.inr (Or.inl ?_)
    rw [← h₁.2, ← h₂.2, heq]
  · refine Or.inr (Or.inr ⟨hgt, ?_⟩)
    have h := congrArg (fun v ↦ v.take u₂.duration) h₁.2
    rw [take_take, min_eq_left hgt.le, h₂.2] at h
    exact h.symm

end Algebra

end MeasurableSignal

end Papers.arxiv_2402_18323
