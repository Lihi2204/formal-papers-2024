module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.MetricSpace.Gluing
public import Papers.arxiv_2402_18323.DifferentialFlow
public import Papers.arxiv_2402_18323.LocalUniformity
public import Papers.arxiv_2402_18323.MeasurableSignalSpace

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Covering.AddCircle

/-!
# Isometry Invariance of Environments, Truncated 3-Star Uniformity, and ODE Flow Bridge

Formalizes `thm:IsometryInvariant`, its lifting corollary over $\mathcal{U}_M$
(`cor:IsometryInvariant`), non-vacuity instantiations on $\mathbb{R} \to S^1$ and
$\mathbf{1} \sqcup \mathbb{R} \to \mathbf{1} \sqcup S^1$ with an explicit non-constant metric
invariant sensor (`ex:WallFollowing`), preservation of pointed local topological uniformity under
the truncated metric on `ThreeStar` (`ex:GraphExplo`), and the connection between
`DifferentialFlow` (`odeFlow`) and `MeasurableSignalSpace.instControlSpace` under standard Lean
axioms.

## Source correspondence (`main.tex`, `arXiv:2402.18323v1`)

- `\label{ex:WallFollowing}` (lines 1972–1989) & non-vacuity: `subsingletonIndicator`,
  `addCircleUnitWitness`, `realWitness`, `real_addCircle_isometryInvariant`,
  `sumEnv_histEquiv_and_nonconstant`.
- `\label{ex:GraphExplo}` (lines 1991–2019): `TruncatedMetric.isLocalTopUniform`,
  `isLocalTopUniform_truncatedMetric_threeStar`.
- `\label{thm:IsometryInvariant}` (lines 2088–2103): `isometryInvariant_xiMap_eq`,
  `isometryInvariantHomomorphism`, `isometryInvariant_histEquiv`, `isometryInvariant_iEquiv`.
- `\label{cor:IsometryInvariant}` (lines 2105–2116): `corIsometryInvariantAction`,
  `cor_isometryInvariant`, `cor_isometryInvariant_canonical`.
- ODE path-action bridge (`\label{eq:defofbarp}`, `\label{prop:pCont}`,
  `\label{def:path-action}`): `odeFlowPathAction`, `odeFlowInitPathAction`,
  `odeFlowInitPathAction_trajectoryMap_eq`, `odeFullEnvironment`, `odeEnvironment`,
  `cor_isometryInvariant_odeEnvironment`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_18323

universe u𝒰 uY u₁ u₂

/-! ### 1. Isometry invariance theorem (`thm:IsometryInvariant`) -/

section IsometryInvarianceTheorem

section SensorCompatibility
variable {Y : Type uY}
variable {X : Type u₁} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
variable {X' : Type u₂} [MetricSpace X'] [CompleteSpace X'] [SeparableSpace X']
variable {w : X → {r : ℝ // 0 < r}} (hw : ∀ x, IsLocalMetricUniformWitness x (w x))
  {w' : X' → {r : ℝ // 0 < r}} (hw' : ∀ x', IsLocalMetricUniformWitness x' (w' x'))
  {g : PolishMetricCode → Y} (hg : IsMetricInvariant CodeIsometric g)
  {f : X' → X} (hf : IsMetricCoveringMap f)
include hw hw' hg hf

/-- Pointwise sensor compatibility along a metric covering map: for local metric uniformity
witnesses `w` on `X` and `w'` on `X'` and an isometry-invariant function `g`,
`g (xiMap w' x') = g (xiMap w (f x'))`. -/
theorem isometryInvariant_xiMap_eq (x' : X') : g (xiMap w' x') = g (xiMap w (f x')) := by
  obtain ⟨ε, hε, hcov⟩ := scaledClosedBall_isometry_of_isMetricCoveringMap hf x'
  have hm : 0 < min ε (min (w' x').1 (w (f x')).1) := lt_min hε (lt_min (w' x').2 (w (f x')).2)
  let δ : {r : ℝ // 0 < r} := ⟨min ε (min (w' x').1 (w (f x')).1) / 2, half_pos hm⟩
  have hδ : δ.1 < min (w' x').1 (w (f x')).1 := (half_lt_self hm).trans_le (min_le_right _ _)
  have h12 := (xiMap_codeIsometric_of_lt hw' (hδ.trans_le (min_le_left _ _))).trans
    (codeIsometric_scaledBallCode_iff.1 (hcov δ ((half_le_self hm.le).trans (min_le_left _ _))))
  exact hg.eq_of_iso
    (h12.trans (xiMap_codeIsometric_of_lt hw (hδ.trans_le (min_le_right _ _))).symm)

/-- Functional composition form of `isometryInvariant_xiMap_eq`:
`g ∘ xiMap w' = (g ∘ xiMap w) ∘ f`. -/
theorem isometryInvariant_sensor_comp : g ∘ xiMap w' = (g ∘ xiMap w) ∘ f :=
  funext (isometryInvariant_xiMap_eq hw hw' hg hf)
end SensorCompatibility

/-- Measurability of the lifted geometry-based sensor `g ∘ xiMap w'` follows from
measurability of `g ∘ xiMap w` and continuity of the metric covering map `f`. -/
theorem isometryInvariant_measurable {Y : Type*} [MeasurableSpace Y]
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {X' : Type*} [MetricSpace X'] [CompleteSpace X'] [SeparableSpace X']
    [MeasurableSpace X'] [BorelSpace X']
    {w : X → {r : ℝ // 0 < r}} (hw : ∀ x, IsLocalMetricUniformWitness x (w x))
    {w' : X' → {r : ℝ // 0 < r}} (hw' : ∀ x', IsLocalMetricUniformWitness x' (w' x'))
    {g : PolishMetricCode → Y} (hg : IsMetricInvariant CodeIsometric g)
    (hh : Measurable (g ∘ xiMap w)) {f : X' → X} (hf : IsMetricCoveringMap f) :
    Measurable (g ∘ xiMap w') :=
  (isometryInvariant_sensor_comp hw hw' hg hf).symm ▸
    hh.comp (isMetricCoveringMap_def f ▸ hf).1.continuous.measurable

section Homomorphism
variable {𝒰 : Type u𝒰} {Y : Type uY} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]
variable {X : Type u₁} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {X' : Type u₂} [MetricSpace X'] [CompleteSpace X'] [SeparableSpace X']
  [MeasurableSpace X'] [BorelSpace X']
variable {w : X → {r : ℝ // 0 < r}} (hw : ∀ x, IsLocalMetricUniformWitness x (w x))
  {w' : X' → {r : ℝ // 0 < r}} (hw' : ∀ x', IsLocalMetricUniformWitness x' (w' x'))
  {g : PolishMetricCode → Y} (hg : IsMetricInvariant CodeIsometric g)
  (hh : Measurable (g ∘ xiMap w))
  {x₀ : X} {x'₀ : X'} {f : X' → X} (hf : IsMetricCoveringMap f) (hx₀ : f x'₀ = x₀)
  (p : InitPathAction 𝒰 X x₀) (p' : InitPathAction 𝒰 X' x'₀) (hp : f ∘ p' = p)
include hw hw' hg hh hf hx₀ hp

/-- Environment homomorphism induced by a pointed metric covering map `f : (X', x'₀) → (X, x₀)`
and an isometry-invariant sensor `g`. -/
noncomputable def isometryInvariantHomomorphism :
    EnvHomomorphism
      (Environment.ofStructure x'₀
        ⟨g ∘ xiMap w', isometryInvariant_measurable hw hw' hg hh hf, p'⟩)
      (Environment.ofStructure x₀ ⟨g ∘ xiMap w, hh, p⟩) where
  toFun := f
  continuous_toFun := (isMetricCoveringMap_def f ▸ hf).1.continuous
  map_init := hx₀
  map_act u := congrFun hp u
  map_sensor x' := isometryInvariant_xiMap_eq hw hw' hg hf x'
@[simp] theorem isometryInvariantHomomorphism_apply (x' : X') :
    isometryInvariantHomomorphism hw hw' hg hh hf hx₀ p p' hp x' = f x' := by rfl

/-- Isometry invariance theorem (historical equivalence): a pointed metric covering map commuting
with initialized path actions between locally metrically uniform Polish spaces yields historically
equivalent environments under any measurable isometry-invariant sensor. -/
theorem isometryInvariant_histEquiv :
    HistEquiv (Environment.ofStructure x₀ ⟨g ∘ xiMap w, hh, p⟩)
      (Environment.ofStructure x'₀
        ⟨g ∘ xiMap w', isometryInvariant_measurable hw hw' hg hh hf, p'⟩) :=
  (isometryInvariantHomomorphism hw hw' hg hh hf hx₀ p p' hp).histEquiv
/-- Isometry invariance theorem ($\mathcal{I}$-equivalence form). -/
theorem isometryInvariant_iEquiv :
    IEquiv (Environment.ofStructure x₀ ⟨g ∘ xiMap w, hh, p⟩)
      (Environment.ofStructure x'₀
        ⟨g ∘ xiMap w', isometryInvariant_measurable hw hw' hg hh hf, p'⟩) :=
  (isometryInvariantHomomorphism hw hw' hg hh hf hx₀ p p' hp).iEquiv
end Homomorphism
end IsometryInvarianceTheorem

/-! ### 2. Lifting corollary over $\mathcal{U}_M$ (`cor:IsometryInvariant`) -/

section IsometryInvarianceCorollary
variable {U : Type*} [MetricSpace U] [BoundedSpace U] [Nonempty U]
variable {Y : Type uY} [MeasurableSpace Y]
variable {X : Type u₁} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {X' : Type u₂} [MetricSpace X']

section CorActionDefs
variable (w : X → {r : ℝ // 0 < r}) (g : PolishMetricCode → Y) (hh : Measurable (g ∘ xiMap w))
  {x₀ : X} (x'₀ : X') (f : X' → X) (hf : IsMetricCoveringMap f) (hx₀ : f x'₀ = x₀)
  (p : InitPathAction (MeasurableSignal U) X x₀)

/-- Canonical lifted initialized path action over `MeasurableSignal U` along a pointed metric
covering map `f : (X', x'₀) → (X, x₀)`. -/
noncomputable def corIsometryInvariantAction : InitPathAction (MeasurableSignal U) X' x'₀ :=
  liftInitPathAction (Environment.ofStructure x₀ ⟨g ∘ xiMap w, hh, p⟩) x'₀ f
    (IsPointedCoveringMap.mk (isMetricCoveringMap_def f ▸ hf).1 hx₀)
theorem corIsometryInvariantAction_def :
    corIsometryInvariantAction w g hh x'₀ f hf hx₀ p =
      liftInitPathAction (Environment.ofStructure x₀ ⟨g ∘ xiMap w, hh, p⟩) x'₀ f
        (IsPointedCoveringMap.mk (isMetricCoveringMap_def f ▸ hf).1 hx₀) := by rfl
theorem corIsometryInvariantAction_comp_apply (u : MeasurableSignal U) :
    f (corIsometryInvariantAction w g hh x'₀ f hf hx₀ p u) = p u :=
  liftInitPathAction_comp (Environment.ofStructure x₀ ⟨g ∘ xiMap w, hh, p⟩) x'₀ f
    (IsPointedCoveringMap.mk (isMetricCoveringMap_def f ▸ hf).1 hx₀) u
end CorActionDefs

section CorollaryTheorems
variable [CompleteSpace X'] [SeparableSpace X'] [MeasurableSpace X'] [BorelSpace X']
  {w : X → {r : ℝ // 0 < r}} (hw : ∀ x, IsLocalMetricUniformWitness x (w x))
  {w' : X' → {r : ℝ // 0 < r}} (hw' : ∀ x', IsLocalMetricUniformWitness x' (w' x'))
  {g : PolishMetricCode → Y} (hg : IsMetricInvariant CodeIsometric g)
  (hh : Measurable (g ∘ xiMap w))
  {x₀ : X} {x'₀ : X'} {f : X' → X} (hf : IsMetricCoveringMap f) (hx₀ : f x'₀ = x₀)
  (p : InitPathAction (MeasurableSignal U) X x₀)
include hw hw' hg hh hf hx₀ p

/-- Canonical-lift version of the isometry-invariance corollary over `MeasurableSignal U`. -/
theorem cor_isometryInvariant_canonical :
    let p' := corIsometryInvariantAction w g hh x'₀ f hf hx₀ p
    HistEquiv (Environment.ofStructure x₀ ⟨g ∘ xiMap w, hh, p⟩)
      (Environment.ofStructure x'₀
        ⟨g ∘ xiMap w', isometryInvariant_measurable hw hw' hg hh hf, p'⟩) ∧
    IEquiv (Environment.ofStructure x₀ ⟨g ∘ xiMap w, hh, p⟩)
      (Environment.ofStructure x'₀
        ⟨g ∘ xiMap w', isometryInvariant_measurable hw hw' hg hh hf, p'⟩) := by
  intro p'; have hp : f ∘ p' = p :=
    funext (corIsometryInvariantAction_comp_apply w g hh x'₀ f hf hx₀ p)
  exact ⟨isometryInvariant_histEquiv hw hw' hg hh hf hx₀ p p' hp,
    isometryInvariant_iEquiv hw hw' hg hh hf hx₀ p p' hp⟩

/-- Isometry-invariance corollary over `MeasurableSignal U`: given a pointed metric covering map
`f : (X', x'₀) → (X, x₀)` and an initialized path action `p` on `X`, there exists a lifted
initialized path action `p'` on `X'` yielding historically and $\mathcal{I}$-equivalent
environments. -/
theorem cor_isometryInvariant :
    ∃ p' : InitPathAction (MeasurableSignal U) X' x'₀, f ∘ p' = p ∧
      HistEquiv (Environment.ofStructure x₀ ⟨g ∘ xiMap w, hh, p⟩)
        (Environment.ofStructure x'₀
          ⟨g ∘ xiMap w', isometryInvariant_measurable hw hw' hg hh hf, p'⟩) ∧
      IEquiv (Environment.ofStructure x₀ ⟨g ∘ xiMap w, hh, p⟩)
        (Environment.ofStructure x'₀
          ⟨g ∘ xiMap w', isometryInvariant_measurable hw hw' hg hh hf, p'⟩) :=
  let hcov := cor_isometryInvariant_canonical hw hw' hg hh hf hx₀ p
  ⟨corIsometryInvariantAction w g hh x'₀ f hf hx₀ p,
    funext (corIsometryInvariantAction_comp_apply w g hh x'₀ f hf hx₀ p), hcov.1, hcov.2⟩
end CorollaryTheorems
end IsometryInvarianceCorollary

/-! ### 3. Explicit non-vacuity on `ℝ → AddCircle 1` and `Unit ⊕ ℝ → Unit ⊕ AddCircle 1` -/

section NonVacuity

private lemma openEmbedding_image_borel_measurable {α γ : Type*} [TopologicalSpace α]
    [TopologicalSpace γ] {f : α → γ} (hf : Topology.IsOpenEmbedding f) {u : Set α}
    (hu : @MeasurableSet α (borel α) u) : @MeasurableSet γ (borel γ) (f '' u) := by
  let m : MeasurableSpace α :=
    { MeasurableSet' := fun s ↦ @MeasurableSet γ (borel γ) (f '' s)
      measurableSet_empty := by simp
      measurableSet_compl := fun s hs ↦ by
        have hcomp : f '' sᶜ = Set.range f \ f '' s := by
          ext y; refine ⟨?_, ?_⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, fun ⟨a, ha, h⟩ ↦ hx (hf.injective h ▸ ha)⟩
          · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, fun h ↦ hx ⟨x, h, rfl⟩, rfl⟩
        rw [hcomp]; exact @MeasurableSet.diff γ (borel γ) _ _
          (MeasurableSpace.measurableSet_generateFrom hf.isOpen_range) hs
      measurableSet_iUnion := fun s hs ↦ by
        rw [Set.image_iUnion]; exact @MeasurableSet.iUnion γ ℕ (borel γ) _ _ hs }
  exact (MeasurableSpace.generateFrom_le fun s hs ↦ (MeasurableSpace.measurableSet_generateFrom
    (hf.isOpenMap s hs) : @MeasurableSet γ (borel γ) (f '' s))) u hu

private lemma borelSpace_sum {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] : BorelSpace (α ⊕ β) := by
  refine ⟨le_antisymm (fun s hs ↦ ?_) (MeasurableSpace.generateFrom_le fun s hs ↦
    measurableSet_sum_iff.2
      ⟨(isOpen_sum_iff.1 hs).1.measurableSet, (isOpen_sum_iff.1 hs).2.measurableSet⟩)⟩
  have h1 := openEmbedding_image_borel_measurable (f := (Sum.inl : α → α ⊕ β))
    IsOpenEmbedding.inl (BorelSpace.measurable_eq (α := α) ▸ (measurableSet_sum_iff.1 hs).1)
  have h2 := openEmbedding_image_borel_measurable (f := (Sum.inr : β → α ⊕ β))
    IsOpenEmbedding.inr (BorelSpace.measurable_eq (α := β) ▸ (measurableSet_sum_iff.1 hs).2)
  have heq : s = (Sum.inl '' (Sum.inl ⁻¹' s)) ∪ (Sum.inr '' (Sum.inr ⁻¹' s)) := by
    ext x; rcases x with x | x <;> simp
  exact heq ▸ @MeasurableSet.union (α ⊕ β) (borel (α ⊕ β)) _ _ h1 h2

/-- Explicit isometry-invariant sensor distinguishing subsingleton closed balls (`0`) from
non-subsingleton closed balls (`1`). -/
noncomputable def subsingletonIndicator (c : PolishMetricCode) : ℕ :=
  @ite ℕ (Subsingleton c.toSet) (Classical.propDecidable _) 0 1
theorem subsingletonIndicator_def (c : PolishMetricCode) :
    subsingletonIndicator c =
      @ite ℕ (Subsingleton c.toSet) (Classical.propDecidable _) 0 1 := by rfl
@[simp] theorem subsingletonIndicator_eq_zero_iff (c : PolishMetricCode) :
    subsingletonIndicator c = 0 ↔ Subsingleton c.toSet := by simp [subsingletonIndicator_def]
@[simp] theorem subsingletonIndicator_eq_one_iff (c : PolishMetricCode) :
    subsingletonIndicator c = 1 ↔ ¬ Subsingleton c.toSet := by simp [subsingletonIndicator_def]

/-- `subsingletonIndicator` is invariant under `CodeIsometric`. -/
theorem isMetricInvariant_subsingletonIndicator :
    IsMetricInvariant CodeIsometric subsingletonIndicator := by
  rw [isMetricInvariant_iff]; intro c₁ c₂ h; rcases codeIsometric_def c₁ c₂ ▸ h with ⟨e⟩
  have hs : Subsingleton c₁.toSet ↔ Subsingleton c₂.toSet := e.toEquiv.subsingleton_congr
  by_cases h1 : Subsingleton c₁.toSet
  · simp [subsingletonIndicator_def, h1, hs.1 h1]
  · simp [subsingletonIndicator_def, h1, mt hs.2 h1]
private lemma subsingletonIndicator_scaledBallCode_eq_one_of_not_subsingleton
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    {x : X} {r : {r : ℝ // 0 < r}} (hs : ¬ Subsingleton (ScaledClosedBall x r)) :
    subsingletonIndicator (scaledBallCode x r) = 1 := by
  rw [subsingletonIndicator_eq_one_iff, scaledBallCode_def]
  exact fun _ ↦ hs (toPolishMetricCode_equiv (ScaledClosedBall x r)).toEquiv.subsingleton

/-- Constant local metric uniformity witness radius `1 / 4` on `AddCircle 1`. -/
noncomputable def addCircleUnitWitness (_ : AddCircle (1 : ℝ)) : {r : ℝ // 0 < r} :=
  ⟨1 / 4, by norm_num⟩
@[simp] theorem addCircleUnitWitness_apply (z : AddCircle (1 : ℝ)) :
    addCircleUnitWitness z = ⟨1 / 4, by norm_num⟩ := by rfl
/-- Constant local metric uniformity witness radius `1 / 8` on `ℝ`. -/
noncomputable def realWitness (_ : ℝ) : {r : ℝ // 0 < r} := ⟨1 / 8, by norm_num⟩
@[simp] theorem realWitness_apply (x : ℝ) : realWitness x = ⟨1 / 8, by norm_num⟩ := by rfl

theorem isLocalMetricUniformWitness_addCircleUnit (z : AddCircle (1 : ℝ)) :
    IsLocalMetricUniformWitness z (addCircleUnitWitness z) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [isLocalMetricUniformWitness_def]; intro δ hδ
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z
  have h14 : (addCircleUnitWitness (x₀ : AddCircle (1 : ℝ))).1 ≤ 1 / 4 := by simp
  exact ⟨((ScaledClosedBall.addCircleEquiv (p := 1) x₀ h14).symm.trans
    (ScaledClosedBall.realRescaleEquiv x₀
      (addCircleUnitWitness (x₀ : AddCircle (1 : ℝ))) δ)).trans
    (ScaledClosedBall.addCircleEquiv (p := 1) x₀ (hδ.le.trans h14))⟩
theorem isLocalMetricUniformWitness_real (x : ℝ) :
    IsLocalMetricUniformWitness x (realWitness x) := by
  rw [isLocalMetricUniformWitness_def]
  exact fun δ _ ↦ ⟨ScaledClosedBall.realRescaleEquiv x (realWitness x) δ⟩

private lemma not_subsingleton_scaledClosedBall_real (x : ℝ) (r : {r : ℝ // 0 < r}) :
    ¬ Subsingleton (ScaledClosedBall x r) := by
  intro hsub
  let b : ScaledClosedBall x r := ⟨x + r.1 / 2, by
    rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos r.2)]
    linarith [r.2]⟩
  have hab := congrArg ScaledClosedBall.val (hsub.elim (ScaledClosedBall.center x r) b)
  rw [ScaledClosedBall.center_val] at hab; change x = x + r.1 / 2 at hab; linarith [r.2]
private lemma not_subsingleton_scaledClosedBall_addCircle (z : AddCircle (1 : ℝ))
    {r : {r : ℝ // 0 < r}} (hr : r.1 ≤ 1 / 4) : ¬ Subsingleton (ScaledClosedBall z r) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact fun hsub ↦ not_subsingleton_scaledClosedBall_real x₀ r
    (@Equiv.subsingleton _ _ (ScaledClosedBall.addCircleEquiv (p := 1) x₀ hr).toEquiv hsub)

/-- Initialized path action of `MeasurableSignal TwoSignControl` on `AddCircle 1` induced by
`lineAction`. -/
noncomputable def addCircleUnitLineAction :
    InitPathAction (MeasurableSignal TwoSignControl) (AddCircle (1 : ℝ)) 0 where
  toFun u := (lineAction u : AddCircle (1 : ℝ))
  continuous_toFun := (AddCircle.continuous_mk' 1).comp lineAction.continuous_toFun
  map_empty := by
    rw [lineAction_apply, MeasurableSignal.controlSpace_empty_eq, circleActionIntegral_empty,
      AddCircle.coe_zero]
@[simp] theorem addCircleUnitLineAction_apply (u : MeasurableSignal TwoSignControl) :
    addCircleUnitLineAction u = (lineAction u : AddCircle (1 : ℝ)) := by rfl
local instance instCompleteSpaceAddCircleUnit : CompleteSpace (AddCircle (1 : ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩; exact complete_of_compact
local instance instSeparableSpaceAddCircleUnit : SeparableSpace (AddCircle (1 : ℝ)) :=
  QuotientAddGroup.mk_surjective.denseRange.separableSpace (AddCircle.continuous_mk' 1)
local instance instBorelSpaceAddCircleUnit : BorelSpace (AddCircle (1 : ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩; exact QuotientAddGroup.borelSpace

theorem measurable_subsingletonIndicator_addCircleUnit :
    Measurable (subsingletonIndicator ∘ xiMap addCircleUnitWitness) :=
  (funext fun z ↦ by rw [Function.comp_apply, xiMap_def]
                     exact subsingletonIndicator_scaledBallCode_eq_one_of_not_subsingleton
                       (not_subsingleton_scaledClosedBall_addCircle z (by simp)) :
    subsingletonIndicator ∘ xiMap addCircleUnitWitness = fun _ ↦ 1) ▸ measurable_const
theorem measurable_subsingletonIndicator_real :
    Measurable (subsingletonIndicator ∘ xiMap realWitness) :=
  (funext fun x ↦ by rw [Function.comp_apply, xiMap_def]
                     exact subsingletonIndicator_scaledBallCode_eq_one_of_not_subsingleton
                       (not_subsingleton_scaledClosedBall_real x (realWitness x)) :
    subsingletonIndicator ∘ xiMap realWitness = fun _ ↦ 1) ▸ measurable_const

/-- `AddCircle 1` environment for the `ℝ → AddCircle 1` non-vacuity instantiation. -/
noncomputable def addCircleUnitEnv : Environment (MeasurableSignal TwoSignControl) ℕ :=
  Environment.ofStructure (0 : AddCircle (1 : ℝ))
    ⟨subsingletonIndicator ∘ xiMap addCircleUnitWitness,
     measurable_subsingletonIndicator_addCircleUnit, addCircleUnitLineAction⟩
theorem addCircleUnitEnv_def :
    addCircleUnitEnv = Environment.ofStructure (0 : AddCircle (1 : ℝ))
      ⟨subsingletonIndicator ∘ xiMap addCircleUnitWitness,
       measurable_subsingletonIndicator_addCircleUnit, addCircleUnitLineAction⟩ := by rfl
/-- `ℝ` environment for the `ℝ → AddCircle 1` non-vacuity instantiation. -/
noncomputable def realEnv : Environment (MeasurableSignal TwoSignControl) ℕ :=
  Environment.ofStructure (0 : ℝ)
    ⟨subsingletonIndicator ∘ xiMap realWitness, measurable_subsingletonIndicator_real, lineAction⟩
theorem realEnv_def : realEnv = Environment.ofStructure (0 : ℝ)
    ⟨subsingletonIndicator ∘ xiMap realWitness,
     measurable_subsingletonIndicator_real, lineAction⟩ := by rfl

/-- Non-vacuity instantiation of `thm:IsometryInvariant` on `ℝ → AddCircle 1` with
scale-normalized radii `1 / 8` and `1 / 4`. -/
theorem real_addCircle_isometryInvariant :
    HistEquiv addCircleUnitEnv realEnv ∧ IEquiv addCircleUnitEnv realEnv := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let H := isometryInvariantHomomorphism isLocalMetricUniformWitness_addCircleUnit
    isLocalMetricUniformWitness_real isMetricInvariant_subsingletonIndicator
    measurable_subsingletonIndicator_addCircleUnit
    isMetricCoveringMap_addCircle_coe (AddCircle.coe_zero (p := 1))
    addCircleUnitLineAction lineAction rfl
  exact ⟨H.histEquiv, H.iEquiv⟩

section SumNonVacuity
/-- Section-scoped disjoint-union metric instance on `Unit ⊕ Y`. -/
noncomputable local instance instMetricSpaceUnitSum {Y : Type*} [MetricSpace Y] :
    MetricSpace (Unit ⊕ Y) := Metric.metricSpaceSum
local instance instBorelSpaceSumUnit {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] : BorelSpace (Unit ⊕ Y) := borelSpace_sum
private lemma one_le_dist_inl_inr_sum {X Y : Type*} [MetricSpace X] [MetricSpace Y] (x : X)
    (y : Y) :
    let _ : MetricSpace (X ⊕ Y) := Metric.metricSpaceSum
    (1 : ℝ) ≤ dist (Sum.inl x) (Sum.inr y) := Metric.Sum.one_le_dist_inl_inr

/-- Constant local metric uniformity witness radius `1 / 4` on `Unit ⊕ AddCircle 1`. -/
noncomputable def sumAddCircleWitness (_ : Unit ⊕ AddCircle (1 : ℝ)) : {r : ℝ // 0 < r} :=
  ⟨1 / 4, by norm_num⟩
@[simp] theorem sumAddCircleWitness_apply (x : Unit ⊕ AddCircle (1 : ℝ)) :
    sumAddCircleWitness x = ⟨1 / 4, by norm_num⟩ := by rfl
/-- Constant local metric uniformity witness radius `1 / 8` on `Unit ⊕ ℝ`. -/
noncomputable def sumRealWitness (_ : Unit ⊕ ℝ) : {r : ℝ // 0 < r} := ⟨1 / 8, by norm_num⟩
@[simp] theorem sumRealWitness_apply (x : Unit ⊕ ℝ) :
    sumRealWitness x = ⟨1 / 8, by norm_num⟩ := by rfl

private lemma subsingleton_scaledClosedBall_inl {Y : Type*} [MetricSpace Y]
    {r : {r : ℝ // 0 < r}} (hr : r.1 < 1) :
    Subsingleton (ScaledClosedBall (Sum.inl () : Unit ⊕ Y) r) := by
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  rcases a with u | y <;> [rcases b with v | y'; skip]
  · cases u; cases v; rfl
  · exfalso; linarith [one_le_dist_inl_inr_sum () y', Metric.mem_closedBall'.1 hb]
  · exfalso; linarith [one_le_dist_inl_inr_sum () y, Metric.mem_closedBall'.1 ha]
private lemma eq_inr_of_mem_closedBall_inr {Y : Type*} [MetricSpace Y] {y : Y}
    {r : ℝ} (hr : r < 1) {z : Unit ⊕ Y} (hz : z ∈ Metric.closedBall (Sum.inr y : Unit ⊕ Y) r) :
    ∃ w : Y, z = Sum.inr w ∧ w ∈ Metric.closedBall y r := by
  rcases z with u | w
  · exfalso; linarith [one_le_dist_inl_inr_sum u y, Metric.mem_closedBall.1 hz]
  · exact ⟨w, rfl, by rw [Metric.mem_closedBall] at hz ⊢; rwa [Metric.isometry_inr.dist_eq] at hz⟩
private noncomputable def scaledClosedBall_inr_equiv {Y : Type*} [MetricSpace Y]
    (y : Y) {r : {r : ℝ // 0 < r}} (hr : r.1 < 1) :
    ScaledClosedBall (Sum.inr y : Unit ⊕ Y) r ≃ᵢ ScaledClosedBall y r :=
  let toFun : ScaledClosedBall (Sum.inr y : Unit ⊕ Y) r → ScaledClosedBall y r := fun a ↦
    let h := eq_inr_of_mem_closedBall_inr hr a.mem; ⟨h.choose, h.choose_spec.2⟩
  have hto : ∀ a, a.val = Sum.inr (toFun a).val := fun a ↦
    (eq_inr_of_mem_closedBall_inr hr a.mem).choose_spec.1
  ⟨⟨toFun, fun b ↦ ⟨Sum.inr b.val, by
      rw [Metric.mem_closedBall, Metric.isometry_inr.dist_eq]
      exact Metric.mem_closedBall.1 b.mem⟩,
    fun a ↦ ScaledClosedBall.ext (hto a).symm,
    fun b ↦ ScaledClosedBall.ext (Sum.inr.inj (hto ⟨Sum.inr b.val, _⟩)).symm⟩,
   Isometry.of_dist_eq fun a b ↦ by
     simp only [ScaledClosedBall.dist_eq]; congr 1
     rw [hto a, hto b, Metric.isometry_inr.dist_eq]⟩

private lemma isLocalMetricUniformWitness_unitSum {Y : Type*} [MetricSpace Y]
    {r₀ : {r : ℝ // 0 < r}} (hr₀ : r₀.1 < 1)
    (hwY : ∀ y : Y, IsLocalMetricUniformWitness y r₀) (x : Unit ⊕ Y) :
    IsLocalMetricUniformWitness x r₀ := by
  rw [isLocalMetricUniformWitness_def]; intro δ hδ; have hδ1 : δ.1 < 1 := hδ.trans hr₀
  rcases x with u | y
  · cases u; have _ := subsingleton_scaledClosedBall_inl (Y := Y) hr₀
    have _ := subsingleton_scaledClosedBall_inl (Y := Y) hδ1
    exact ⟨⟨⟨fun _ ↦ ScaledClosedBall.center _ _, fun _ ↦ ScaledClosedBall.center _ _,
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
      Isometry.of_dist_eq fun a b ↦ by rw [Subsingleton.elim a b, dist_self, dist_self]⟩⟩
  · obtain ⟨e⟩ := (isLocalMetricUniformWitness_def y r₀ ▸ hwY y) δ hδ
    exact ⟨((scaledClosedBall_inr_equiv y hr₀).trans e).trans
      (scaledClosedBall_inr_equiv y hδ1).symm⟩
theorem isLocalMetricUniformWitness_sumAddCircle (x : Unit ⊕ AddCircle (1 : ℝ)) :
    IsLocalMetricUniformWitness x (sumAddCircleWitness x) := by
  rw [sumAddCircleWitness_apply]; exact isLocalMetricUniformWitness_unitSum (by norm_num)
    (fun z ↦ by
      simpa [addCircleUnitWitness_apply] using isLocalMetricUniformWitness_addCircleUnit z) x
theorem isLocalMetricUniformWitness_sumReal (x : Unit ⊕ ℝ) :
    IsLocalMetricUniformWitness x (sumRealWitness x) := by
  rw [sumRealWitness_apply]; exact isLocalMetricUniformWitness_unitSum (by norm_num)
    (fun y ↦ by simpa [realWitness_apply] using isLocalMetricUniformWitness_real y) x

private lemma subsingletonIndicator_unitSum_inl {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [SeparableSpace Y] {w : Unit ⊕ Y → {r : ℝ // 0 < r}} (hw : (w (Sum.inl ())).1 < 1) :
    subsingletonIndicator (xiMap w (Sum.inl ())) = 0 := by
  rw [xiMap_def, subsingletonIndicator_eq_zero_iff, scaledBallCode_def]
  have _ := subsingleton_scaledClosedBall_inl (Y := Y) hw
  exact (toPolishMetricCode_equiv
    (ScaledClosedBall (Sum.inl () : Unit ⊕ Y) (w (Sum.inl ())))).symm.toEquiv.subsingleton
private lemma subsingletonIndicator_unitSum_inr {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [SeparableSpace Y] {w : Unit ⊕ Y → {r : ℝ // 0 < r}} {y : Y} (hw : (w (Sum.inr y)).1 < 1)
    (hns : ¬ Subsingleton (ScaledClosedBall y (w (Sum.inr y)))) :
    subsingletonIndicator (xiMap w (Sum.inr y)) = 1 :=
  xiMap_def w (Sum.inr y) ▸ subsingletonIndicator_scaledBallCode_eq_one_of_not_subsingleton
    fun hs ↦ hns (@Equiv.subsingleton _ _ (scaledClosedBall_inr_equiv y hw).symm.toEquiv hs)
private lemma measurable_subsingletonIndicator_unitSum {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [SeparableSpace Y] [MeasurableSpace Y] (w : Unit ⊕ Y → {r : ℝ // 0 < r})
    (hw₀ : (w (Sum.inl ())).1 < 1)
    (hw₁ : ∀ y : Y, (w (Sum.inr y)).1 < 1 ∧ ¬ Subsingleton (ScaledClosedBall y (w (Sum.inr y)))) :
    Measurable (subsingletonIndicator ∘ xiMap w) := by
  have heq : subsingletonIndicator ∘ xiMap w = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) := by
    ext x; rcases x with u | y
    · cases u; exact subsingletonIndicator_unitSum_inl hw₀
    · exact subsingletonIndicator_unitSum_inr (hw₁ y).1 (hw₁ y).2
  exact heq ▸ measurable_const.sumElim measurable_const
theorem measurable_subsingletonIndicator_sumAddCircle :
    Measurable (subsingletonIndicator ∘ xiMap sumAddCircleWitness) :=
  measurable_subsingletonIndicator_unitSum sumAddCircleWitness (by simp; norm_num) fun z ↦
    ⟨by simp; norm_num, not_subsingleton_scaledClosedBall_addCircle z (by simp)⟩
theorem measurable_subsingletonIndicator_sumReal :
    Measurable (subsingletonIndicator ∘ xiMap sumRealWitness) :=
  measurable_subsingletonIndicator_unitSum sumRealWitness (by simp; norm_num) fun y ↦
    ⟨by simp; norm_num, not_subsingleton_scaledClosedBall_real y (sumRealWitness (Sum.inr y))⟩

private lemma isEvenlyCovered_sumMap_inl {E₁ X₁ E₂ X₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace X₁] [TopologicalSpace E₂] [TopologicalSpace X₂]
    {f : E₁ → X₁} (g : E₂ → X₂) (hf : IsCoveringMap f) (y₁ : X₁) :
    IsEvenlyCovered (Sum.map f g) (Sum.inl y₁) ((Sum.map f g) ⁻¹' {Sum.inl y₁}) := by
  let s : Set (X₁ ⊕ X₂) := Set.range Sum.inl
  have hs : IsOpen s := IsOpenEmbedding.inl.isOpen_range
  have hpre : Sum.map f g ⁻¹' s = Set.range (Sum.inl : E₁ → E₁ ⊕ E₂) := by
    ext (e₁ | e₂) <;> simp [s]
  let eX : X₁ ≃ₜ s := IsOpenEmbedding.inl.toIsEmbedding.toHomeomorph
  let eE : (Sum.map f g ⁻¹' s) ≃ₜ E₁ :=
    (Homeomorph.setCongr hpre).trans IsOpenEmbedding.inl.toIsEmbedding.toHomeomorph.symm
  have hcomp : Subtype.val ∘ ((eX ∘ f) ∘ eE) = fun e : (Sum.map f g ⁻¹' s) ↦ Sum.map f g e := by
    ext ⟨e₁ | e₂, he⟩
    · change (eX (f (IsOpenEmbedding.inl.toIsEmbedding.toHomeomorph.symm
        ⟨Sum.inl e₁, ⟨e₁, rfl⟩⟩))).1 = Sum.inl (f e₁)
      rw [IsEmbedding.toHomeomorph_symm_apply, IsEmbedding.toHomeomorph_apply_coe]
    · simp [s] at he
  have hcov := (((hf y₁).homeomorph_comp eX).comp_homeomorph eE).subtypeVal_comp s hs
  rw [show (eX y₁).1 = Sum.inl y₁ from IsEmbedding.toHomeomorph_apply_coe _ _, hcomp] at hcov
  exact (hcov.comp_subtypeVal s hs (hpre ▸ IsOpenEmbedding.inl.isOpen_range)
    ⟨y₁, rfl⟩).to_isEvenlyCovered_preimage
private lemma isCoveringMap_sumMap {E₁ X₁ E₂ X₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace X₁] [TopologicalSpace E₂] [TopologicalSpace X₂]
    {f : E₁ → X₁} {g : E₂ → X₂} (hf : IsCoveringMap f) (hg : IsCoveringMap g) :
    IsCoveringMap (Sum.map f g) := by
  rintro (y₁ | y₂)
  · exact isEvenlyCovered_sumMap_inl g hf y₁
  · have hswap : (Homeomorph.sumComm X₂ X₁ ∘ Sum.map g f) ∘ Homeomorph.sumComm E₁ E₂ =
        Sum.map f g := by ext (e₁ | e₂) <;> rfl
    have hev := ((isEvenlyCovered_sumMap_inl f hg y₂).homeomorph_comp
      (Homeomorph.sumComm X₂ X₁)).comp_homeomorph (Homeomorph.sumComm E₁ E₂)
    rw [hswap] at hev; exact hev.to_isEvenlyCovered_preimage

/-- Covering map `Unit ⊕ ℝ → Unit ⊕ AddCircle 1` fixing `Sum.inl ()` and wrapping `ℝ` onto
`AddCircle 1`. -/
def sumCoverMap : Unit ⊕ ℝ → Unit ⊕ AddCircle (1 : ℝ) := Sum.map id (↑)
@[simp] theorem sumCoverMap_inl (u : Unit) : sumCoverMap (Sum.inl u) = Sum.inl u := by rfl
@[simp] theorem sumCoverMap_inr (x : ℝ) :
    sumCoverMap (Sum.inr x) = Sum.inr (x : AddCircle (1 : ℝ)) := by rfl

theorem isMetricCoveringMap_sumCoverMap : IsMetricCoveringMap sumCoverMap := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [isMetricCoveringMap_def]
  refine ⟨isCoveringMap_sumMap (IsCoveringMap.of_discreteTopology id)
    (AddCircle.isCoveringMap_coe (p := 1)), fun x' ↦ ?_⟩
  rcases x' with u | x
  · refine ⟨1 / 2, by norm_num, ?_⟩; rw [isometryOn_def]; intro a b ha hb
    rcases a with ua | xa <;> [rcases b with ub | xb; skip]
    · cases ua; cases ub; simp
    · exfalso; linarith [one_le_dist_inl_inr_sum u xb, Metric.mem_ball'.1 hb]
    · exfalso; linarith [one_le_dist_inl_inr_sum u xa, Metric.mem_ball'.1 ha]
  · obtain ⟨r, hr, hiso⟩ := (isMetricCoveringMap_def ((↑) : ℝ → AddCircle (1 : ℝ)) ▸
      isMetricCoveringMap_addCircle_coe (p := 1)).2 x
    refine ⟨min r (1 / 2), lt_min hr (by norm_num), ?_⟩
    rw [isometryOn_def] at hiso ⊢; intro a b ha hb
    have hlt1 : min r (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
    rcases eq_inr_of_mem_closedBall_inr hlt1 (Metric.ball_subset_closedBall ha) with ⟨xa, rfl, _⟩
    rcases eq_inr_of_mem_closedBall_inr hlt1 (Metric.ball_subset_closedBall hb) with ⟨xb, rfl, _⟩
    simp only [sumCoverMap_inr, Metric.isometry_inr.dist_eq]
    rw [Metric.mem_ball, Metric.isometry_inr.dist_eq] at ha hb
    exact hiso (ha.trans_le (min_le_left _ _)) (hb.trans_le (min_le_left _ _))

/-- Initialized path action on `Unit ⊕ AddCircle 1` starting at `Sum.inr 0`. -/
noncomputable def sumAddCircleAction :
    InitPathAction (MeasurableSignal TwoSignControl) (Unit ⊕ AddCircle (1 : ℝ)) (Sum.inr 0) where
  toFun u := Sum.inr (addCircleUnitLineAction u)
  continuous_toFun := continuous_inr.comp addCircleUnitLineAction.continuous_toFun
  map_empty := by rw [addCircleUnitLineAction.apply_empty]
@[simp] theorem sumAddCircleAction_apply (u : MeasurableSignal TwoSignControl) :
    sumAddCircleAction u = Sum.inr (addCircleUnitLineAction u) := by rfl
/-- Initialized path action on `Unit ⊕ ℝ` starting at `Sum.inr 0`. -/
noncomputable def sumRealAction :
    InitPathAction (MeasurableSignal TwoSignControl) (Unit ⊕ ℝ) (Sum.inr 0) where
  toFun u := Sum.inr (lineAction u)
  continuous_toFun := continuous_inr.comp lineAction.continuous_toFun
  map_empty := by rw [lineAction.apply_empty]
@[simp] theorem sumRealAction_apply (u : MeasurableSignal TwoSignControl) :
    sumRealAction u = Sum.inr (lineAction u) := by rfl

/-- Non-vacuity theorem on `Unit ⊕ ℝ → Unit ⊕ AddCircle 1`: the induced environments are both
historically equivalent and $\mathcal{I}$-equivalent via `sumCoverMap`, while the shared sensor
distinguishes the isolated point (`0`) from the continuum component (`1`). -/
theorem sumEnv_histEquiv_and_nonconstant :
    let E : Environment (MeasurableSignal TwoSignControl) ℕ :=
      Environment.ofStructure (Sum.inr (0 : AddCircle (1 : ℝ)))
        ⟨subsingletonIndicator ∘ xiMap sumAddCircleWitness,
         measurable_subsingletonIndicator_sumAddCircle, sumAddCircleAction⟩
    let E' : Environment (MeasurableSignal TwoSignControl) ℕ :=
      Environment.ofStructure (Sum.inr (0 : ℝ))
        ⟨subsingletonIndicator ∘ xiMap sumRealWitness,
         measurable_subsingletonIndicator_sumReal, sumRealAction⟩
    HistEquiv E E' ∧ IEquiv E E' ∧ E.h (Sum.inl ()) = 0 ∧ E.h (Sum.inr 0) = 1 ∧
      E.h (Sum.inl ()) ≠ E.h (Sum.inr 0) := by
  intro E E'
  have hz : sumCoverMap (Sum.inr (0 : ℝ)) = Sum.inr (0 : AddCircle (1 : ℝ)) := by simp
  have hp : sumCoverMap ∘ sumRealAction = sumAddCircleAction := funext fun u ↦ by
    change Sum.inr ((lineAction u : ℝ) : AddCircle (1 : ℝ)) = Sum.inr (addCircleUnitLineAction u)
    rfl
  have h0 : E.h (Sum.inl ()) = 0 := subsingletonIndicator_unitSum_inl (by simp; norm_num)
  have h1v : E.h (Sum.inr 0) = 1 := subsingletonIndicator_unitSum_inr (by simp; norm_num)
    (not_subsingleton_scaledClosedBall_addCircle 0 (by simp))
  let H := isometryInvariantHomomorphism isLocalMetricUniformWitness_sumAddCircle
    isLocalMetricUniformWitness_sumReal isMetricInvariant_subsingletonIndicator
    measurable_subsingletonIndicator_sumAddCircle
    isMetricCoveringMap_sumCoverMap hz sumAddCircleAction sumRealAction hp
  exact ⟨H.histEquiv, H.iEquiv, h0, h1v, by rw [h0, h1v]; norm_num⟩
end SumNonVacuity
end NonVacuity

/-! ### 4. Truncated metric local topological uniformity (`ex:GraphExplo`) -/

section TruncatedMetricTopUniformity

namespace TruncatedMetric
variable {X : Type*} [MetricSpace X]

theorem dist_le_half (a b : TruncatedMetric X) : dist a b ≤ 1 / 2 := by
  rw [TruncatedMetric.dist_eq]; exact min_le_right _ _
theorem mem_ball_iff_of_le_half {c : TruncatedMetric X} {r : ℝ} (hr : r ≤ 1 / 2)
    (a : TruncatedMetric X) : a ∈ Metric.ball c r ↔ a.val ∈ Metric.ball c.val r := by
  rw [Metric.mem_ball, Metric.mem_ball, TruncatedMetric.dist_eq, min_lt_iff]
  exact ⟨fun h ↦ h.elim id fun h' ↦ absurd h' (not_lt.2 hr), fun h ↦ Or.inl h⟩
theorem image_ball_eq_of_le_half (c : X) {r : ℝ} (hr : r ≤ 1 / 2) :
    truncatedMetricHomeomorph X '' Metric.ball c r =
      Metric.ball (truncatedMetricHomeomorph X c) r := by
  ext a; simp only [Set.mem_image]
  refine ⟨?_, fun ha ↦ ⟨(truncatedMetricHomeomorph X).symm a, ?_,
      (truncatedMetricHomeomorph X).apply_symm_apply a⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [mem_ball_iff_of_le_half hr, truncatedMetricHomeomorph_apply,
      truncatedMetricHomeomorph_apply]
  · rw [truncatedMetricHomeomorph_symm_apply]
    have ha' := (mem_ball_iff_of_le_half hr a).1 ha; rwa [truncatedMetricHomeomorph_apply] at ha'
private lemma image_ball_val_eq {c : TruncatedMetric X} {r : ℝ} (hr : r ≤ 1 / 2) :
    truncatedMetricHomeomorph X '' Metric.ball c.val r = Metric.ball c r := by
  rw [image_ball_eq_of_le_half c.val hr]
  exact congrArg (Metric.ball · r) (TruncatedMetric.ext (truncatedMetricHomeomorph_apply _))
theorem radius_le_half_of_ball_subset_ne_univ {c₁ : TruncatedMetric X} {r₁ : ℝ}
    {S : Set (TruncatedMetric X)} (hsub : Metric.ball c₁ r₁ ⊆ S) (hproper : S ≠ Set.univ) :
    r₁ ≤ 1 / 2 := by
  by_contra hgt
  exact hproper (Set.eq_univ_iff_forall.2 fun y ↦ hsub
    ((dist_le_half y c₁).trans_lt (lt_of_not_ge hgt)))

/-- Preservation of pointed local topological uniformity under the truncated metric
$d'(x, y) = \min(d(x, y), 1/2)$ (`ex:GraphExplo`). -/
theorem isLocalTopUniform (hloc : IsLocalTopUniform X (metricBallBasis X)) :
    IsLocalTopUniform (TruncatedMetric X) (metricBallBasis (TruncatedMetric X)) := by
  rw [isLocalTopUniform_def] at hloc ⊢
  refine ⟨isTopologicalBasis_metricBallBasis (TruncatedMetric X), fun x' ↦ ?_⟩
  by_cases hnt : Nontrivial X
  · let x : X := x'.val; obtain ⟨y, hyx⟩ := exists_ne x; obtain ⟨O, hOB, hxO, hO_iso⟩ := hloc.2 x
    obtain ⟨r₀, hr₀, hsub_O⟩ := Metric.isOpen_iff.1 (hloc.1.isOpen hOB) x hxO
    let δ : ℝ := min r₀ (min (1 / 2) (dist y x))
    have hδ_pos : 0 < δ := lt_min hr₀ (lt_min (by norm_num) (dist_pos.2 hyx))
    have hδ_le : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    let O' : Set X := Metric.ball x δ; let φ := truncatedMetricHomeomorph X
    obtain ⟨eO⟩ := hO_iso O' ((mem_metricBallBasis_iff).2 ⟨x, δ, hδ_pos, rfl⟩)
      (Metric.mem_ball_self hδ_pos) ((Metric.ball_subset_ball (min_le_left _ _)).trans hsub_O)
    let O'' : Set (TruncatedMetric X) := Metric.ball x' δ
    have him_O' : φ '' O' = O'' := image_ball_val_eq hδ_le
    have hO''_ne_univ : O'' ≠ Set.univ := fun huniv ↦ by
      have hyb : φ y ∈ Metric.ball x' δ := show φ y ∈ O'' from huniv ▸ Set.mem_univ _
      rw [mem_ball_iff_of_le_half hδ_le, truncatedMetricHomeomorph_apply] at hyb
      have hδ_dyx : δ ≤ dist y x := (min_le_right _ _).trans (min_le_right _ _)
      linarith [Metric.mem_ball.1 hyb, hδ_dyx]
    refine ⟨O'', (mem_metricBallBasis_iff).2 ⟨x', δ, hδ_pos, rfl⟩,
      Metric.mem_ball_self hδ_pos, ?_⟩
    rintro O₁'' hO₁''B hx'O₁ hsub₁
    obtain ⟨c₁, r₁, hr₁_pos, rfl⟩ := (mem_metricBallBasis_iff).1 hO₁''B
    have hr₁_le : r₁ ≤ 1 / 2 := radius_le_half_of_ball_subset_ne_univ hsub₁ hO''_ne_univ
    let O₁' : Set X := Metric.ball c₁.val r₁
    have hO₁'_sub : O₁' ⊆ O' := fun z hz ↦ by
      have hz1 : φ z ∈ Metric.ball c₁ r₁ := (mem_ball_iff_of_le_half hr₁_le (φ z)).2 (by
        dsimp only [φ]; rwa [truncatedMetricHomeomorph_apply])
      have hz2 := (mem_ball_iff_of_le_half hδ_le (φ z)).1 (hsub₁ hz1)
      dsimp only [φ] at hz2; rwa [truncatedMetricHomeomorph_apply] at hz2
    obtain ⟨e₁⟩ := hO_iso O₁' ((mem_metricBallBasis_iff).2 ⟨c₁.val, r₁, hr₁_pos, rfl⟩)
      ((mem_ball_iff_of_le_half hr₁_le x').1 hx'O₁)
      (hO₁'_sub.trans ((Metric.ball_subset_ball (min_le_left _ _)).trans hsub_O))
    have him₁ : φ '' O₁' = Metric.ball c₁ r₁ := image_ball_val_eq hr₁_le
    exact ⟨((φ.isEmbedding.homeomorphImage O₁').trans (Homeomorph.setCongr him₁)).symm.trans
      ((e₁.trans eO.symm).trans
        ((φ.isEmbedding.homeomorphImage O').trans (Homeomorph.setCongr him_O')))⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨Metric.ball x' 1, (mem_metricBallBasis_iff).2 ⟨x', 1, one_pos, rfl⟩,
      Metric.mem_ball_self one_pos, fun O₁ _ hx'O₁ _ ↦ ?_⟩
    have hO₁ : O₁ = Metric.ball x' 1 := by
      ext z; have hzx' : z = x' := TruncatedMetric.ext (Subsingleton.elim z.val x'.val)
      subst hzx'; exact ⟨fun _ ↦ Metric.mem_ball_self one_pos, fun _ ↦ hx'O₁⟩
    subst hO₁; exact ⟨Homeomorph.refl _⟩
end TruncatedMetric

/-- The 3-star 1-complex equipped with the truncated metric $d'(x, y) = \min(d(x, y), 1/2)$
preserves pointed local topological uniformity for its metric ball basis (`ex:GraphExplo`). -/
theorem isLocalTopUniform_truncatedMetric_threeStar :
    IsLocalTopUniform (TruncatedMetric ThreeStar) (metricBallBasis (TruncatedMetric ThreeStar)) :=
  TruncatedMetric.isLocalTopUniform isLocalTopUniform_threeStar
end TruncatedMetricTopUniformity

/-! ### 5. Bridge between `DifferentialFlow` and `MeasurableSignalSpace` path actions -/

section DifferentialFlowBridge
section ActionDefs
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MetricSpace U] [BoundedSpace U] [Nonempty U]
variable (f : E → U → E) (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
  (hf_uc : UniformContinuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)

/-- Full path action $r : \mathcal{U}_M \times E \to E$ induced by a globally state-Lipschitz,
uniformly continuous, zero-bounded Carathéodory vector field $f : E \times U \to E$. -/
noncomputable def odeFlowPathAction : PathAction (MeasurableSignal U) E where
  toFun := odeFlow f hf_lip hf_uc.continuous hf_bdd
  continuous_uncurry := continuous_odeFlow f hf_lip hf_uc hf_bdd
  act_empty := odeFlow_empty f hf_lip hf_uc.continuous hf_bdd
  act_segment := odeFlow_segment f hf_lip hf_uc.continuous hf_bdd
@[simp] theorem odeFlowPathAction_apply (u : MeasurableSignal U) (x : E) :
    odeFlowPathAction f hf_lip hf_uc hf_bdd u x =
      odeFlow f hf_lip hf_uc.continuous hf_bdd u x := by rfl
theorem odeFlowPathAction_satisfiesConcatLaw :
    SatisfiesConcatLaw (odeFlowPathAction f hf_lip hf_uc hf_bdd) :=
  (odeFlowPathAction f hf_lip hf_uc hf_bdd).satisfiesConcatLaw

/-- Initialized path action $r_{x_0} : (\mathcal{U}_M, \varnothing) \to (E, x_0)$ generated by
the Carathéodory ODE flow starting at `x₀`. -/
noncomputable def odeFlowInitPathAction (x₀ : E) : InitPathAction (MeasurableSignal U) E x₀ :=
  (odeFlowPathAction f hf_lip hf_uc hf_bdd).toInitPathAction x₀
@[simp] theorem odeFlowInitPathAction_apply (x₀ : E) (u : MeasurableSignal U) :
    odeFlowInitPathAction f hf_lip hf_uc hf_bdd x₀ u =
      odeFlow f hf_lip hf_uc.continuous hf_bdd u x₀ := by
  rw [odeFlowInitPathAction, PathAction.toInitPathAction_apply, odeFlowPathAction_apply]

/-- Compatibility between the abstract trajectory map of `odeFlowInitPathAction` and the
Carathéodory integral trajectory `odeFlowTrajectory`. -/
theorem odeFlowInitPathAction_trajectoryMap_eq (x₀ : E) (u : MeasurableSignal U) :
    (odeFlowInitPathAction f hf_lip hf_uc hf_bdd x₀).trajectoryMap u =
      odeFlowTrajectory f hf_lip hf_uc.continuous hf_bdd u x₀ := by
  let γ := odeFlowTrajectory f hf_lip hf_uc.continuous hf_bdd u x₀
  have hγ := isCaratheodorySol_odeFlowTrajectory f hf_lip hf_uc.continuous hf_bdd u x₀
  have hdur : ((odeFlowInitPathAction f hf_lip hf_uc hf_bdd x₀).trajectoryMap u).duration =
      γ.duration := by
    rw [InitPathAction.duration_trajectoryMap, MeasurableSignal.controlSpace_duration_eq,
      duration_odeFlowTrajectory]
  refine Trajectory.ext_eval hdur fun t ↦ ?_
  rw [InitPathAction.trajectoryMap_eval, odeFlowInitPathAction_apply,
    MeasurableSignal.controlSpace_take_eq]
  let γt : Trajectory E := ⟨(u.take t).duration, fun s ↦ γ.eval (Real.toNNReal s.1),
    γ.continuous_eval.comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  have hγt_eval : ∀ {s : ℝ}, s ≤ (u.take t).duration →
      γt.eval (Real.toNNReal s) = γ.eval (Real.toNNReal s) := fun {s} hs ↦ by
    rw [γt.eval_of_le (Real.toNNReal_le_iff_le_coe.2 hs)]; exact congrArg γ.eval Real.toNNReal_coe
  have hγt_sol : IsCaratheodorySol f (u.take t) x₀ γt := by
    rw [isCaratheodorySol_iff]; refine ⟨rfl, fun s hs ↦ ?_⟩
    rw [hγt_eval hs.2, hγ.eval_eq ⟨hs.1,
      hs.2.trans (NNReal.coe_le_coe.2 (MeasurableSignal.duration_take u t ▸ min_le_right _ _))⟩]
    refine congrArg (x₀ + ·) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [MeasurableSignal.coeFn_take u t,
      (by simp [ae_iff] : ∀ᵐ (r : ℝ) ∂volume, r ≠ s)] with r hr hne hr_Ioc
    rw [Set.uIoc_of_le hs.1] at hr_Ioc
    have hr_lt : r < (u.take t).duration := (lt_of_le_of_ne hr_Ioc.2 hne).trans_le hs.2
    rw [hr (by rw [← MeasurableSignal.duration_take]; exact ⟨hr_Ioc.1.le, hr_lt⟩),
      hγt_eval hr_lt.le]
  have htarg := congrArg Trajectory.target
    (eq_odeFlowTrajectory_of_isCaratheodorySol hf_lip hf_uc.continuous hf_bdd hγt_sol)
  rw [← odeFlow_def] at htarg; rw [← htarg, Trajectory.target_def, γt.eval_of_le le_rfl]
  change γ.eval (Real.toNNReal ((u.take t).duration : ℝ)) = γ.eval t
  rw [Real.toNNReal_coe, MeasurableSignal.duration_take]
  rcases le_total t u.duration with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, γ.eval_of_ge (t := t) (hγ.duration_eq.symm ▸ ht), Trajectory.target_def,
      hγ.duration_eq]
end ActionDefs

section Environments
variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace U] [BoundedSpace U] [Nonempty U] [MeasurableSpace Y]
section OdeEnvDefs
variable (x₀ : E) (h : E → Y) (hh : Measurable h) (f : E → U → E)
  (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
  (hf_uc : UniformContinuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)

/-- Full environment generated by a Carathéodory differential flow on a separable Banach space
`E`. -/
noncomputable def odeFullEnvironment : FullEnvironment (MeasurableSignal U) Y where
  X := E; x₀ := x₀; h := h; measurable_h := hh; p := odeFlowPathAction f hf_lip hf_uc hf_bdd
theorem odeFullEnvironment_def : odeFullEnvironment x₀ h hh f hf_lip hf_uc hf_bdd =
    ⟨E, x₀, h, hh, odeFlowPathAction f hf_lip hf_uc hf_bdd⟩ := by rfl
/-- Initialized environment generated by a Carathéodory differential flow on `E`. -/
noncomputable def odeEnvironment : Environment (MeasurableSignal U) Y :=
  Environment.ofStructure x₀ ⟨h, hh, odeFlowInitPathAction f hf_lip hf_uc hf_bdd x₀⟩
theorem odeEnvironment_def : odeEnvironment x₀ h hh f hf_lip hf_uc hf_bdd =
    Environment.ofStructure x₀ ⟨h, hh, odeFlowInitPathAction f hf_lip hf_uc hf_bdd x₀⟩ := by rfl
theorem odeFullEnvironment_toEnvironment_eq :
    (odeFullEnvironment x₀ h hh f hf_lip hf_uc hf_bdd).toEnvironment =
      odeEnvironment x₀ h hh f hf_lip hf_uc hf_bdd := by rfl
end OdeEnvDefs

/-- Isometry invariance applied to an ODE-generated environment: any pointed metric covering map
`f_cov : (X', x'₀) → (E, x₀)` lifts the differential flow path action to an equivalent environment
on `X'`. -/
theorem cor_isometryInvariant_odeEnvironment
    {w : E → {r : ℝ // 0 < r}} (hw : ∀ x, IsLocalMetricUniformWitness x (w x))
    {X' : Type u₂} [MetricSpace X'] [CompleteSpace X'] [SeparableSpace X']
    [MeasurableSpace X'] [BorelSpace X']
    {w' : X' → {r : ℝ // 0 < r}} (hw' : ∀ x', IsLocalMetricUniformWitness x' (w' x'))
    {g : PolishMetricCode → Y} (hg : IsMetricInvariant CodeIsometric g)
    (hh : Measurable (g ∘ xiMap w)) (f : E → U → E)
    (hf_lip : ∃ L : ℝ≥0, ∀ u (x₁ x₂ : E), ‖f x₁ u - f x₂ u‖ ≤ L * ‖x₁ - x₂‖)
    (hf_uc : UniformContinuous (Function.uncurry f)) (hf_bdd : ∃ M : ℝ, ∀ u : U, ‖f 0 u‖ ≤ M)
    {x₀ : E} {x'₀ : X'} {f_cov : X' → E} (hf_cov : IsMetricCoveringMap f_cov)
    (hx₀ : f_cov x'₀ = x₀) :
    ∃ p' : InitPathAction (MeasurableSignal U) X' x'₀,
      f_cov ∘ p' = odeFlowInitPathAction f hf_lip hf_uc hf_bdd x₀ ∧
      HistEquiv (odeEnvironment x₀ (g ∘ xiMap w) hh f hf_lip hf_uc hf_bdd)
        (Environment.ofStructure x'₀
          ⟨g ∘ xiMap w', isometryInvariant_measurable hw hw' hg hh hf_cov, p'⟩) ∧
      IEquiv (odeEnvironment x₀ (g ∘ xiMap w) hh f hf_lip hf_uc hf_bdd)
        (Environment.ofStructure x'₀
          ⟨g ∘ xiMap w', isometryInvariant_measurable hw hw' hg hh hf_cov, p'⟩) :=
  cor_isometryInvariant hw hw' hg hh hf_cov hx₀
    (odeFlowInitPathAction f hf_lip hf_uc hf_bdd x₀)
end Environments
end DifferentialFlowBridge

end Papers.arxiv_2402_18323
