module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Liang, Xiankun Ren, Wenxiang Sun,
   Edson Vargas, "On the phenomenon of topological chaos and statistical triviality",
   arXiv:2408.00285, https://arxiv.org/abs/2408.00285, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129229. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00285.ConnectedFamily
public import Papers.arxiv_2408_00285.SuspensionConstruction

import PaperLib.Topology.Dimension.TotallyNormal

/-!
# Main Theorem: Connected Infinite-Dimensional Chaotic and Statistically Trivial Families

This module assembles the 5-dimensional smooth Riemannian suspension manifold `SuspensionManifold`
and $C^\infty$ chaotic statistically trivial vector field `stepOneVectorField` (Section 3, Step 1)
with the convex even-power multiplier perturbation family `connectedChaoticFamily` (Section 3,
Step 2) to establish the Main Theorem (`\label{Main thm}`) of `arXiv:2408.00285` inside
`Papers.«arxiv-2408.00285»` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with intended-domain instantiations and compiling errata witnesses.

## Main declarations

* `restrictVectorField_le_top_eq_restrictCrSection`, `mainChaoticFamily`,
  `mainConeChaoticFamily`: canonical Step 1–Step 2 bridge on `SuspensionManifold`.
* `mainTheorem_on_suspensionManifold`, `mainTheorem_cone_on_suspensionManifold`,
  `main_theorem_riemannian`, `main_theorem`: the Main Theorem (`\label{Main thm}`): on the compact
  connected 5-dimensional smooth Riemannian manifold `SuspensionManifold`, for every $r \in
  \mathbb{N}_\infty$ with $1 \le r$, there exists a connected subset $\mathcal{A} \subseteq
  \mathcal{T}^r(\Omega)$ of topologically chaotic and statistically trivial $C^r$ vector fields
  with infinite covering dimension (`coveringDim ↥𝒜 = ⊤`) and infinite-dimensional real span.
* `isMinimalAttractingCenter_stepOneVectorField`,
  `isMinimalAttractingCenter_of_mem_mainChaoticFamily`,
  `hittingTime_gt_two_of_mem_mainChaoticFamily`,
  `isNaturalTimeChangedFlow_stepOne_evenPowVectorField`: intended-domain instantiations of
  Zhou's characterization, Claim 3.4, Rohlin's cocycle, and Proposition 2.5 on `SuspensionManifold`.
* `not_isLiteralMinimalAttractingCenter_stepOneVectorField`,
  `not_exists_stepTwoBetaFamily_literal`, `stepTwoBetaRepaired`,
  `exists_stepTwoBetaFamily_repaired`, `coveringDim_continuousOn_injOn_Ico_le_one`,
  `coveringDim_twoPointCurve_mainChaoticFamily_le_one`: compiling counterexamples and sharp
  repairs for source discrepancies.

## Source correspondence

* Source file: `main.tex` (`arXiv:2408.00285`)
* `\label{Main thm}` (Section 1, lines 304–311): `mainTheorem_on_suspensionManifold`,
  `main_theorem_riemannian`, `main_theorem`.
* Section 3, Step 1 + Step 2 synthesis (lines 439–907): `mainChaoticFamily`,
  `mainConeChaoticFamily`, `isMinimalAttractingCenter_of_mem_mainChaoticFamily`,
  `hittingTime_gt_two_of_mem_mainChaoticFamily`,
  `isNaturalTimeChangedFlow_stepOne_evenPowVectorField`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_00285

open Bundle ContMDiffSection Filter Flow Function MeasureTheory Metric Set Topology
  TopologicalSpace
open scoped ContDiff ENNReal Manifold

/-! ### 1. Synthesis of Step 1 and Step 2: the Main Theorem -/

section ConsistencyAndMainFamily

/-- `ConnectedFamily.restrictVectorField` from $C^\infty$ to $C^r$ coincides with
`SuspensionConstruction.restrictCrSection`. -/
theorem restrictVectorField_le_top_eq_restrictCrSection {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {r : ℕ∞} (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    restrictVectorField (le_top : r ≤ ⊤) X = restrictCrSection X r := by
  ext x; rw [restrictVectorField_apply, restrictCrSection_apply]

/-- The connected infinite-dimensional family $\mathcal{A}^r = \mathrm{conv}\{Y_{2(k+1)} \mid k \in
\mathbb{N}\}$ of $C^r$ vector fields on `SuspensionManifold`. -/
def mainChaoticFamily (r : ℕ∞) :
    Set Cₛ^(r : ℕ∞ω)⟮suspensionModel; suspensionModelSpace,
      (TangentSpace suspensionModel : SuspensionManifold → Type _)⟯ :=
  connectedChaoticFamily stepOneSingularity
    (restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField)

lemma mainChaoticFamily_def (r : ℕ∞) :
    mainChaoticFamily r = connectedChaoticFamily stepOneSingularity
      (restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField) := by rfl

/-- The convex dominated-multiplier cone $\mathcal{A}_1^r \subseteq \mathcal{T}^r(\Omega)$
containing `mainChaoticFamily r` on `SuspensionManifold`. -/
def mainConeChaoticFamily (r : ℕ∞) :
    Set Cₛ^(r : ℕ∞ω)⟮suspensionModel; suspensionModelSpace,
      (TangentSpace suspensionModel : SuspensionManifold → Type _)⟯ :=
  dominatedMultiplierFamily stepOneSingularity
    (restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField)

lemma mainConeChaoticFamily_def (r : ℕ∞) :
    mainConeChaoticFamily r = dominatedMultiplierFamily stepOneSingularity
      (restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField) := by rfl

/-- `mainChaoticFamily r` is contained in `mainConeChaoticFamily r`. -/
theorem mainChaoticFamily_subset_mainConeChaoticFamily (r : ℕ∞) :
    mainChaoticFamily r ⊆ mainConeChaoticFamily r :=
  connectedChaoticFamily_subset_dominatedMultiplierFamily stepOneSingularity
    (restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField)

/-- Each even-power perturbed field $Y_{2(k+1)}$ belongs to `mainChaoticFamily r`. -/
theorem evenPowVectorField_mem_mainChaoticFamily (r : ℕ∞) (k : ℕ) :
    evenPowVectorField stepOneSingularity
      (restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField) k ∈ mainChaoticFamily r :=
  evenPowVectorField_mem_connectedChaoticFamily stepOneSingularity _ k

/-- Main Theorem instantiated on the concrete 5-dimensional compact connected boundaryless smooth
Riemannian suspension manifold `SuspensionManifold`: for every $r \in \mathbb{N}_\infty$ with
$1 \le r$, `mainChaoticFamily r` is a connected subset of `chaoticStatTrivialSet hr` with covering
dimension $\top$ and infinite-dimensional real span. -/
theorem mainTheorem_on_suspensionManifold {r : ℕ∞} (hr : 1 ≤ r) :
    let _ := canonicalTopology (I := suspensionModel) (F := suspensionModelSpace)
      (V := (TangentSpace suspensionModel : SuspensionManifold → Type _)) (n := (r : ℕ∞ω))
    let 𝒜 := mainChaoticFamily r
    𝒜 ⊆ chaoticStatTrivialSet hr ∧
      (∀ Y ∈ 𝒜, IsTopChaoticStatTrivial (toFlow Y hr)) ∧
      IsConnected 𝒜 ∧
      coveringDim ↥𝒜 = ⊤ ∧
      ¬ FiniteDimensional ℝ (Submodule.span ℝ 𝒜) := by
  intro _ 𝒜
  have hXr : restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField ∈
      chaoticStatTrivialSet (I := suspensionModel) (M := SuspensionManifold) hr :=
    mem_chaoticStatTrivialSet_restrictVectorField hr (le_top : r ≤ ⊤)
      isTopChaoticStatTrivial_stepOneVectorField.1
  have hp : (toFlow (restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField) hr).stationarySet =
      {stepOneSingularity} := by
    rw [toFlow_restrictVectorField hr (le_top : r ≤ ⊤) stepOneVectorField]
    exact isTopChaoticStatTrivial_stepOneVectorField.2.1
  have hsub : 𝒜 ⊆ chaoticStatTrivialSet hr :=
    connectedChaoticFamily_subset_chaoticStatTrivialSet hr hXr hp
  have hdim : 1 ≤ Module.finrank ℝ suspensionModelSpace := by
    rw [finrank_suspensionModelSpace]; norm_num
  obtain ⟨hconn, hcov, hnfin⟩ :=
    isConnected_and_coveringDim_eq_top_connectedChaoticFamily hr hdim hp
  exact ⟨hsub, fun Y hY ↦ hsub hY, hconn, hcov, hnfin⟩

/-- Analogous Main Theorem conclusions for the larger convex cone `mainConeChaoticFamily r`. -/
theorem mainTheorem_cone_on_suspensionManifold {r : ℕ∞} (hr : 1 ≤ r) :
    let _ := canonicalTopology (I := suspensionModel) (F := suspensionModelSpace)
      (V := (TangentSpace suspensionModel : SuspensionManifold → Type _)) (n := (r : ℕ∞ω))
    let 𝒜₁ := mainConeChaoticFamily r
    𝒜₁ ⊆ chaoticStatTrivialSet hr ∧
      (∀ Y ∈ 𝒜₁, IsTopChaoticStatTrivial (toFlow Y hr)) ∧
      IsConnected 𝒜₁ ∧
      coveringDim ↥𝒜₁ = ⊤ ∧
      ¬ FiniteDimensional ℝ (Submodule.span ℝ 𝒜₁) := by
  intro _ 𝒜₁
  have hXr : restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField ∈
      chaoticStatTrivialSet (I := suspensionModel) (M := SuspensionManifold) hr :=
    mem_chaoticStatTrivialSet_restrictVectorField hr (le_top : r ≤ ⊤)
      isTopChaoticStatTrivial_stepOneVectorField.1
  have hp : (toFlow (restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField) hr).stationarySet =
      {stepOneSingularity} := by
    rw [toFlow_restrictVectorField hr (le_top : r ≤ ⊤) stepOneVectorField]
    exact isTopChaoticStatTrivial_stepOneVectorField.2.1
  have hsub : 𝒜₁ ⊆ chaoticStatTrivialSet hr :=
    dominatedMultiplierFamily_subset_chaoticStatTrivialSet hr hXr hp
  have hdim : 1 ≤ Module.finrank ℝ suspensionModelSpace := by
    rw [finrank_suspensionModelSpace]; norm_num
  obtain ⟨hconn, hcov, hnfin⟩ :=
    isConnected_and_coveringDim_eq_top_dominatedMultiplierFamily hr hdim hp
  exact ⟨hsub, fun Y hY ↦ hsub hY, hconn, hcov, hnfin⟩

/-- **Main Theorem (Riemannian 5-manifold form)**: there exists a 5-dimensional compact connected
boundaryless smooth Riemannian manifold $M$ such that for every $r \in \{1, 2, \dots, +\infty\}$
there is a subset $\mathcal{A} \subseteq \mathcal{T}^r(M)$ whose elements all induce topologically
chaotic and statistically trivial flows and which is connected with infinite covering dimension and
infinite-dimensional linear span. -/
theorem main_theorem_riemannian :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
      (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : IsManifold I ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I M) (_ : MeasurableSpace M) (_ : BorelSpace M),
      Module.finrank ℝ E = 5 ∧
      ∀ {r : ℕ∞} (hr : 1 ≤ r),
        let _ := canonicalTopology (I := I) (F := E) (V := (TangentSpace I : M → Type _))
          (n := (r : ℕ∞ω))
        ∃ 𝒜 : Set Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯,
          𝒜 ⊆ chaoticStatTrivialSet hr ∧
          (∀ Y ∈ 𝒜, IsTopChaoticStatTrivial (toFlow Y hr)) ∧
          IsConnected 𝒜 ∧
          coveringDim ↥𝒜 = ⊤ ∧
          ¬ FiniteDimensional ℝ (Submodule.span ℝ 𝒜) :=
  ⟨suspensionModelSpace, inferInstance, inferInstance, inferInstance,
    ModelProd ℝ (ModelPi fun _ : Fin 4 ↦ ℝ), inferInstance, suspensionModel, inferInstance,
    SuspensionManifold, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    finrank_suspensionModelSpace, fun {_} hr ↦
      ⟨mainChaoticFamily _, mainTheorem_on_suspensionManifold hr⟩⟩

/-- **Main Theorem** (`\label{Main thm}`): there exists a compact connected boundaryless smooth
manifold $M$ such that for every $r = 1, 2, \dots, +\infty$ there exists
$\mathcal{A} \subseteq \mathcal{T}^r(M)$ such that every $Y \in \mathcal{A}$ is topologically
chaotic and statistically trivial, $\mathcal{A}$ is connected under the canonical $C^r$ topology,
and $\mathcal{A}$ is infinite-dimensional (`coveringDim ↥𝒜 = ⊤` and
`¬ FiniteDimensional ℝ (Submodule.span ℝ 𝒜)`). -/
theorem main_theorem :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
      (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : IsManifold I ∞ M)
      (_ : MeasurableSpace M) (_ : BorelSpace M),
      1 ≤ Module.finrank ℝ E ∧
      ∀ {r : ℕ∞} (hr : 1 ≤ r),
        let _ := canonicalTopology (I := I) (F := E) (V := (TangentSpace I : M → Type _))
          (n := (r : ℕ∞ω))
        ∃ 𝒜 : Set Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯,
          𝒜 ⊆ chaoticStatTrivialSet hr ∧
          (∀ Y ∈ 𝒜, IsTopChaoticStatTrivial (toFlow Y hr)) ∧
          IsConnected 𝒜 ∧
          coveringDim ↥𝒜 = ⊤ ∧
          ¬ FiniteDimensional ℝ (Submodule.span ℝ 𝒜) := by
  obtain ⟨E, _, _, _, H, _, I, _, M, _, _, _, _, _, _, _, _, _, _, hdim, hmain⟩ :=
    main_theorem_riemannian
  exact ⟨E, inferInstance, inferInstance, inferInstance, H, inferInstance, I, inferInstance,
    M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, by omega, hmain⟩

end ConsistencyAndMainFamily

/-! ### 2. Intended-domain instantiations on `SuspensionManifold` -/

section IntendedDomainInstantiations

/-- On `SuspensionManifold`, `{stepOneSingularity}` is the minimal attracting center of
`toFlow stepOneVectorField le_top` and coincides with `ergodicSupportClosure`. -/
theorem isMinimalAttractingCenter_stepOneVectorField :
    IsMinimalAttractingCenter (toFlow stepOneVectorField (le_top : 1 ≤ (⊤ : ℕ∞)))
        {stepOneSingularity} ∧
      ergodicSupportClosure (toFlow stepOneVectorField (le_top : 1 ≤ (⊤ : ℕ∞))) =
        {stepOneSingularity} :=
  ⟨(isAttractingCenter_singleton_of_ergodicFlowMeasures_eq_singleton_dirac
      isTopChaoticStatTrivial_stepOneVectorField.2.2.1).1,
    ergodicSupportClosure_eq_singleton_of_ergodicFlowMeasures_eq_singleton_dirac
      isTopChaoticStatTrivial_stepOneVectorField.2.2.1⟩

/-- Every $Y \in \mathrm{mainChaoticFamily}\;r$ has a dense orbit, unique stationary point
`stepOneSingularity`, unique invariant/ergodic measure `Measure.dirac stepOneSingularity`, and
minimal attracting center `{stepOneSingularity}`. -/
theorem isMinimalAttractingCenter_of_mem_mainChaoticFamily {r : ℕ∞} (hr : 1 ≤ r)
    {Y : Cₛ^(r : ℕ∞ω)⟮suspensionModel; suspensionModelSpace,
      (TangentSpace suspensionModel : SuspensionManifold → Type _)⟯}
    (hY : Y ∈ mainChaoticFamily r) :
    (∃ x : SuspensionManifold, Dense ((toFlow Y hr).orbit x)) ∧
      (toFlow Y hr).stationarySet = {stepOneSingularity} ∧
      ergodicFlowMeasures (toFlow Y hr) = {Measure.dirac stepOneSingularity} ∧
      invariantFlowMeasures (toFlow Y hr) = {Measure.dirac stepOneSingularity} ∧
      IsMinimalAttractingCenter (toFlow Y hr) {stepOneSingularity} := by
  have hp_base :
      (toFlow (restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField) hr).stationarySet =
        {stepOneSingularity} := by
    rw [toFlow_restrictVectorField hr (le_top : r ≤ ⊤) stepOneVectorField]
    exact isTopChaoticStatTrivial_stepOneVectorField.2.1
  have htop := (mainTheorem_on_suspensionManifold hr).2.1 Y hY
  rcases htop with ⟨hdense, p, hp_Y, herg_Y⟩
  have hattr : IsAttractingCenter (toFlow Y hr) {stepOneSingularity} :=
    isAttractingCenter_singleton_of_mem_connectedChaoticFamily hr hp_base
      (isAttractingCenter_singleton_of_ergodicFlowMeasures_eq_singleton_dirac (by
        rw [toFlow_restrictVectorField hr (le_top : r ≤ ⊤) stepOneVectorField]
        exact isTopChaoticStatTrivial_stepOneVectorField.2.2.1)).2 hY
  have hp_mem : stepOneSingularity ∈ (toFlow Y hr).stationarySet := by
    have hY_cone := connectedChaoticFamily_subset_dominatedMultiplierFamily stepOneSingularity _ hY
    rw [mem_dominatedMultiplierFamily_iff] at hY_cone
    rcases hY_cone with ⟨α, _, _, hz, rfl⟩
    rw [stationarySet_toFlow_smul]
    exact Or.inl ((hz stepOneSingularity).mpr rfl)
  obtain ⟨hmin_Y, herg_sing⟩ :=
    ergodicFlowMeasures_eq_singleton_dirac_of_isAttractingCenter_singleton hp_mem hattr
  have hp_eq : p = stepOneSingularity := by
    have hdir : Measure.dirac p = Measure.dirac stepOneSingularity :=
      mem_singleton_iff.mp (herg_sing ▸ herg_Y ▸ mem_singleton (Measure.dirac p))
    have heval := congrArg (fun ν : Measure SuspensionManifold ↦ ν ({p} : Set SuspensionManifold))
      hdir
    rw [Measure.dirac_apply' p (measurableSet_singleton p),
      Measure.dirac_apply' stepOneSingularity (measurableSet_singleton p)] at heval
    by_contra hne
    rw [indicator_of_mem (mem_singleton p),
      indicator_of_notMem (fun hmem ↦ hne (mem_singleton_iff.mp hmem).symm)] at heval
    exact one_ne_zero heval
  rw [hp_eq] at hp_Y
  exact ⟨hdense, hp_Y, herg_sing,
    invariantFlowMeasures_eq_singleton_dirac_of_isAttractingCenter_singleton hp_mem hattr, hmin_Y⟩

/-- Hitting-time lower bound $> 2$ (Claim 3.4) instantiated on every $Y \in
\mathrm{mainChaoticFamily}\;r$ on `SuspensionManifold`. -/
theorem hittingTime_gt_two_of_mem_mainChaoticFamily {r : ℕ∞} (hr : 1 ≤ r)
    {Y : Cₛ^(r : ℕ∞ω)⟮suspensionModel; suspensionModelSpace,
      (TangentSpace suspensionModel : SuspensionManifold → Type _)⟯}
    (hY : Y ∈ mainChaoticFamily r) {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < δ₂ ∧
      ∀ x ∈ frontier (Metric.ball stepOneSingularity δ₁), ∀ s : ℝ, 0 ≤ s →
        toFlow Y hr s x ∈ frontier (Metric.ball stepOneSingularity δ₂) → 2 < s :=
  exists_inner_radius_frontier_hitting_time_gt_two_of_mem_connectedChaoticFamily hr hY hδ₂

/-- Rohlin reparameterization cocycle and integral norm-ratio identity (Proposition 2.5)
instantiated between `stepOneVectorField` and `evenPowVectorField stepOneSingularity
stepOneVectorField k` on `SuspensionManifold`. -/
theorem isNaturalTimeChangedFlow_stepOne_evenPowVectorField (k : ℕ) :
    let X := stepOneVectorField
    let Y := evenPowVectorField stepOneSingularity X k
    let θ := fun p : ↥((toFlow X (le_top : 1 ≤ (⊤ : ℕ∞))).stationarySet)ᶜ × ℝ ↦
      integralReparam (toFlow X (le_top : 1 ≤ (⊤ : ℕ∞)))
        (restrictSmoothFun ⊤ (evenPowMultiplier suspensionModel stepOneSingularity k)) p.1.1 p.2
    IsNaturalTimeChangedFlow X Y (le_top : 1 ≤ (⊤ : ℕ∞)) θ ∧
      ∀ (x : ↥((toFlow X (le_top : 1 ≤ (⊤ : ℕ∞))).stationarySet)ᶜ) (t : ℝ),
        θ (x, t) = ∫ s in (0 : ℝ)..t,
          ‖X (toFlow X (le_top : 1 ≤ (⊤ : ℕ∞)) s x.1)‖ /
            ‖Y (toFlow X (le_top : 1 ≤ (⊤ : ℕ∞)) s x.1)‖ := by
  intro X Y θ
  let α := restrictSmoothFun ⊤ (evenPowMultiplier suspensionModel stepOneSingularity k)
  have hpos : ∀ q ∉ (toFlow X (le_top : 1 ≤ (⊤ : ℕ∞))).stationarySet,
      0 < α q ∧ α q ≤ 1 := by
    intro q hq
    rw [isTopChaoticStatTrivial_stepOneVectorField.2.1, mem_singleton_iff] at hq
    simp only [α, restrictSmoothFun_apply]
    exact ⟨evenPowMultiplier_pos_iff.mpr hq, evenPowMultiplier_le_one stepOneSingularity k q⟩
  have hY_eq : Y = α • X := evenPowVectorField_def stepOneSingularity X k
  have hnat : IsNaturalTimeChangedFlow X Y (le_top : 1 ≤ (⊤ : ℕ∞)) θ := by
    rw [hY_eq]
    exact isNaturalTimeChangedFlow_smul_of_pos_on_compl α X (le_top : 1 ≤ (⊤ : ℕ∞)) hpos
  exact ⟨hnat, fun x t ↦
    reparam_eq_integral_norm_div_of_isNaturalTimeChangedFlow hnat x t⟩

end IntendedDomainInstantiations

/-! ### 3. Compiling errata counterexamples and sharp repairs -/

section ErrataWitnesses

/-- On the 5-dimensional compact connected smooth Riemannian manifold `SuspensionManifold`,
`{stepOneSingularity}` is the minimal attracting center of `toFlow stepOneVectorField le_top`
under `IsMinimalAttractingCenter` (`isMinimalAttractingCenter_stepOneVectorField`), yet fails the
literal definition in Section 2.1 (`main.tex` lines 331–342) because $\emptyset \subsetneq
\{stepOneSingularity\}$ is compact and flow-invariant. -/
theorem not_isLiteralMinimalAttractingCenter_stepOneVectorField :
    ¬ IsLiteralMinimalAttractingCenter (toFlow stepOneVectorField (le_top : 1 ≤ (⊤ : ℕ∞)))
      {stepOneSingularity} :=
  not_isLiteralMinimalAttractingCenter_of_nonempty _ _

/-- In Section 3, Step 2 (`main.tex` lines 673–685), no family $\beta^\theta : \mathbb{R} \to
\mathbb{R}$ ($\theta \in (0, 1)$) satisfying $\beta^\theta(\tau) = 0 \iff \tau = 0$ can satisfy
either condition (1) ($\beta^\theta(\tau) < \tau^2$ on $(-\theta/2, \theta/2)$) or condition (3)
($\beta^{\theta_1}(\tau) < \beta^{\theta_2}(\tau)$ on $(-\theta_1/2, \theta_1/2)$) across the
unpunctured intervals, because both fail at $\tau = 0$. -/
theorem not_exists_stepTwoBetaFamily_literal :
    (¬ ∃ β : ℝ → ℝ → ℝ,
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ τ, β θ τ = 0 ↔ τ = 0) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ioo (-θ / 2) (θ / 2), β θ τ < τ ^ 2)) ∧
    (¬ ∃ β : ℝ → ℝ → ℝ,
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ τ, β θ τ = 0 ↔ τ = 0) ∧
      (∀ θ₁ ∈ Ioo (0 : ℝ) 1, ∀ θ₂ ∈ Ioo (0 : ℝ) 1, θ₁ < θ₂ →
        ∀ τ ∈ Ioo (-θ₁ / 2) (θ₁ / 2), β θ₁ τ < β θ₂ τ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, hz, hlt⟩
    have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have h0mem : (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ) / 2) ((1 / 2 : ℝ) / 2) := by
      constructor <;> norm_num
    have h0 : β (1 / 2) 0 = 0 := (hz (1 / 2) hmem 0).mpr rfl
    have hbad := hlt (1 / 2) hmem 0 h0mem
    linarith
  · rintro ⟨β, hz, hmono⟩
    have hmem₁ : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hmem₂ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have h0mem : (0 : ℝ) ∈ Ioo (-(1 / 3 : ℝ) / 2) ((1 / 3 : ℝ) / 2) := by
      constructor <;> norm_num
    have h1 : β (1 / 3) 0 = 0 := (hz (1 / 3) hmem₁ 0).mpr rfl
    have h2 : β (1 / 2) 0 = 0 := (hz (1 / 2) hmem₂ 0).mpr rfl
    have hbad := hmono (1 / 3) hmem₁ (1 / 2) hmem₂ (by norm_num) 0 h0mem
    linarith

/-- Explicit smooth cutoff family $\beta^\theta \in C^\infty(\mathbb{R}, [0, 1])$ for $\theta \in
(0, 1)$ realizing the sharp punctured repair of `main.tex` lines 673–687. -/
def stepTwoBetaRepaired (θ τ : ℝ) : ℝ :=
  let s := Real.smoothTransition ((τ ^ 2 - (θ / 2) ^ 2) / (θ ^ 2 - (θ / 2) ^ 2))
  (θ / 2) * τ ^ 2 * (1 - s) + s

/-- `stepTwoBetaRepaired` satisfies smoothness, $\beta^\theta(\tau) = 0 \iff \tau = 0$, the
punctured bound $\beta^\theta(\tau) < \tau^2$ on $(-\theta/2, \theta/2) \setminus \{0\}$,
exterior normalization $\beta^\theta = 1$ on $\mathbb{R} \setminus (-\theta, \theta)$,
punctured strict monotonicity $\beta^{\theta_1}(\tau) < \beta^{\theta_2}(\tau)$ on
$(-\theta_1/2, \theta_1/2) \setminus \{0\}$, and $\lim_{\theta \to 0^+} \beta^\theta(\tau) = 1$
for every $\tau \ne 0$. -/
theorem exists_stepTwoBetaFamily_repaired :
    ∃ β : ℝ → ℝ → ℝ,
      (∀ θ ∈ Ioo (0 : ℝ) 1, ContDiff ℝ ∞ (β θ)) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ τ, β θ τ ∈ Icc 0 1) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ τ, β θ τ = 0 ↔ τ = 0) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ioo (-θ / 2) (θ / 2), τ ≠ 0 → β θ τ < τ ^ 2) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ (Ioo (-θ) θ)ᶜ, β θ τ = 1) ∧
      (∀ θ₁ ∈ Ioo (0 : ℝ) 1, ∀ θ₂ ∈ Ioo (0 : ℝ) 1, θ₁ < θ₂ →
        ∀ τ ∈ Ioo (-θ₁ / 2) (θ₁ / 2), τ ≠ 0 → β θ₁ τ < β θ₂ τ) ∧
      (∀ τ : ℝ, τ ≠ 0 → Tendsto (fun θ ↦ β θ τ) (𝓝[>] 0) (𝓝 1)) := by
  refine ⟨stepTwoBetaRepaired, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ hθ
    have htr : ContDiff ℝ ∞ (fun τ : ℝ ↦
        Real.smoothTransition ((τ ^ 2 - (θ / 2) ^ 2) / (θ ^ 2 - (θ / 2) ^ 2))) :=
      Real.smoothTransition.contDiff.comp
        (((contDiff_id.pow 2).sub contDiff_const).div_const _)
    exact (((contDiff_const.mul (contDiff_id.pow 2)).mul (contDiff_const.sub htr)).add htr)
  · intro θ hθ τ
    dsimp only [stepTwoBetaRepaired]
    set s := Real.smoothTransition ((τ ^ 2 - (θ / 2) ^ 2) / (θ ^ 2 - (θ / 2) ^ 2))
    have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
    have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
    have hq0 : 0 ≤ (θ / 2) * τ ^ 2 := mul_nonneg (half_pos hθ.1).le (sq_nonneg τ)
    refine ⟨add_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hs1)) hs0, ?_⟩
    rcases le_or_gt (τ ^ 2) (θ ^ 2) with hle | hgt
    · have hq1 : (θ / 2) * τ ^ 2 ≤ 1 := by
        have hθ1 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.1.le hθ.2.le
        have h2 : θ / 2 ≤ 1 := by linarith [hθ.2]
        nlinarith [hq0, hθ.1]
      calc (θ / 2) * τ ^ 2 * (1 - s) + s ≤ 1 * (1 - s) + s := by gcongr
        _ = 1 := by ring
    · have hden : 0 < θ ^ 2 - (θ / 2) ^ 2 := by nlinarith [hθ.1]
      have hs1_eq : s = 1 := by
        apply Real.smoothTransition.one_of_one_le
        rw [one_le_div hden]
        linarith
      simp [hs1_eq]
  · intro θ hθ τ
    dsimp only [stepTwoBetaRepaired]
    set s := Real.smoothTransition ((τ ^ 2 - (θ / 2) ^ 2) / (θ ^ 2 - (θ / 2) ^ 2))
    refine ⟨fun h0 ↦ ?_, fun hτ ↦ ?_⟩
    · by_contra hne
      have hsq : 0 < τ ^ 2 := sq_pos_iff.mpr hne
      have hden : 0 < θ ^ 2 - (θ / 2) ^ 2 := by nlinarith [hθ.1]
      rcases le_or_gt (τ ^ 2) ((θ / 2) ^ 2) with hle | hgt
      · have hs0 : s = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hden.le)
        have hpos : 0 < (θ / 2) * τ ^ 2 * (1 - s) + s := by
          rw [hs0, sub_zero, mul_one, add_zero]
          exact mul_pos (half_pos hθ.1) hsq
        linarith
      · have hs_pos : 0 < s := Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr hgt) hden)
        have hterm : 0 ≤ (θ / 2) * τ ^ 2 * (1 - s) :=
          mul_nonneg (mul_nonneg (half_pos hθ.1).le hsq.le)
            (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        linarith
    · subst hτ
      have hden : 0 < θ ^ 2 - (θ / 2) ^ 2 := by nlinarith [hθ.1]
      have hs0 : s = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hθ.1]) hden.le)
      simp [hs0]
  · intro θ hθ τ hτ hne
    have hden : 0 < θ ^ 2 - (θ / 2) ^ 2 := by nlinarith [hθ.1]
    have hτ2 : τ ^ 2 ≤ (θ / 2) ^ 2 := by nlinarith [hτ.1, hτ.2]
    have hs0 : Real.smoothTransition ((τ ^ 2 - (θ / 2) ^ 2) / (θ ^ 2 - (θ / 2) ^ 2)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hτ2) hden.le)
    rw [stepTwoBetaRepaired, hs0]
    have hsq : 0 < τ ^ 2 := sq_pos_iff.mpr hne
    nlinarith [hθ.2]
  · intro θ hθ τ hτ
    have hden : 0 < θ ^ 2 - (θ / 2) ^ 2 := by nlinarith [hθ.1]
    have hle_abs : θ ≤ |τ| := by
      by_contra hlt
      push Not at hlt
      exact hτ (abs_lt.mp hlt)
    have hsq : θ ^ 2 ≤ τ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hθ.1.le hle_abs 2
    have hs1 : Real.smoothTransition ((τ ^ 2 - (θ / 2) ^ 2) / (θ ^ 2 - (θ / 2) ^ 2)) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [one_le_div hden]
      linarith
    rw [stepTwoBetaRepaired, hs1]
    ring
  · intro θ₁ hθ₁ θ₂ hθ₂ hθlt τ hτ hne
    have hden₁ : 0 < θ₁ ^ 2 - (θ₁ / 2) ^ 2 := by nlinarith [hθ₁.1]
    have hden₂ : 0 < θ₂ ^ 2 - (θ₂ / 2) ^ 2 := by nlinarith [hθ₂.1]
    have hτ2₁ : τ ^ 2 ≤ (θ₁ / 2) ^ 2 := by nlinarith [hτ.1, hτ.2]
    have hτ2₂ : τ ^ 2 ≤ (θ₂ / 2) ^ 2 := hτ2₁.trans (by nlinarith [hθ₁.1, hθlt])
    have hs₁ : Real.smoothTransition ((τ ^ 2 - (θ₁ / 2) ^ 2) / (θ₁ ^ 2 - (θ₁ / 2) ^ 2)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hτ2₁) hden₁.le)
    have hs₂ : Real.smoothTransition ((τ ^ 2 - (θ₂ / 2) ^ 2) / (θ₂ ^ 2 - (θ₂ / 2) ^ 2)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hτ2₂) hden₂.le)
    rw [stepTwoBetaRepaired, stepTwoBetaRepaired, hs₁, hs₂]
    have hsq : 0 < τ ^ 2 := sq_pos_iff.mpr hne
    nlinarith
  · intro τ hτ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hτ)] with θ hθ
    have hden : 0 < θ ^ 2 - (θ / 2) ^ 2 := by nlinarith [hθ.1]
    have hsq : θ ^ 2 ≤ τ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hθ.1.le hθ.2.le 2
    have hs1 : Real.smoothTransition ((τ ^ 2 - (θ / 2) ^ 2) / (θ ^ 2 - (θ / 2) ^ 2)) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [one_le_div hden]
      linarith
    rw [stepTwoBetaRepaired, hs1]
    ring

/-- Any continuous injective 1-parameter curve $\gamma : [0, 1] \to V$ into a Hausdorff space $V$
has image $\gamma([0, 1))$ of covering dimension at most $1$ (and hence not infinite covering
dimension $\top$). -/
theorem coveringDim_continuousOn_injOn_Ico_le_one {V : Type*} [TopologicalSpace V] [T2Space V]
    {γ : ℝ → V} (hcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hinj : InjOn γ (Icc (0 : ℝ) 1)) :
    coveringDim ↥(γ '' Ico (0 : ℝ) 1) ≤ 1 ∧ coveringDim ↥(γ '' Ico (0 : ℝ) 1) ≠ ⊤ := by
  let f : ↥(Icc (0 : ℝ) 1) → V := fun t ↦ γ t.1
  have hf_cont : Continuous f := continuousOn_iff_continuous_domRestrict.mp hcont
  have hf_inj : Injective f := fun t₁ t₂ h ↦ Subtype.ext (hinj t₁.2 t₂.2 h)
  let _ : CompactSpace ↥(Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hf_emb : IsEmbedding f := (hf_cont.isClosedEmbedding hf_inj).isEmbedding
  let e : ↥(Icc (0 : ℝ) 1) ≃ₜ ↥(range f) := hf_emb.toHomeomorph
  have hsub : γ '' Ico (0 : ℝ) 1 ⊆ range f := by
    rintro y ⟨t, ht, rfl⟩
    exact ⟨⟨t, Ico_subset_Icc_self ht⟩, rfl⟩
  let ι₁ : ↥(γ '' Ico (0 : ℝ) 1) → ↥(range f) := fun y ↦ ⟨y.1, hsub y.2⟩
  have hι₁_emb : IsEmbedding ι₁ :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : ↥(γ '' Ico (0 : ℝ) 1) → V)).codRestrict
      (range f) fun y ↦ hsub y.2
  let ι : ↥(γ '' Ico (0 : ℝ) 1) → ℝ := fun y ↦ (e.symm (ι₁ y)).1
  have hι_emb : IsEmbedding ι :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : ↥(Icc (0 : ℝ) 1) → ℝ)).comp
      (e.symm.isEmbedding.comp hι₁_emb)
  have hreal_dim : coveringDim ℝ = (1 : WithBot ℕ∞) := by
    rw [(Homeomorph.funUnique (Fin 1) ℝ).symm.coveringDim_congr, coveringDim_pi_real 1]
    simp
  have hle : coveringDim ↥(γ '' Ico (0 : ℝ) 1) ≤ 1 := by
    have : TotallyNormalSpace ℝ := totallyNormalSpace_real
    exact hι_emb.coveringDim_le.trans_eq hreal_dim
  refine ⟨hle, ne_of_lt (hle.trans_lt ?_)⟩
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 1)

/-- Concrete 1-parameter curve $t \mapsto (1 - t) Y_2 + t Y_4$ inside `mainChaoticFamily r` on
`SuspensionManifold`: its image over $[0, 1)$ is connected and lies in $\mathcal{T}^r(\Omega)$, yet
has covering dimension at most $1$ ($\ne \top$), illustrating why a 1-parameter family cannot
achieve infinite covering dimension whereas `mainChaoticFamily r` ($\mathrm{conv}\{Y_{2(k+1)}\}$)
has `coveringDim = ⊤`. -/
theorem coveringDim_twoPointCurve_mainChaoticFamily_le_one {r : ℕ∞} (hr : 1 ≤ r) :
    let _ := canonicalTopology (I := suspensionModel) (F := suspensionModelSpace)
      (V := (TangentSpace suspensionModel : SuspensionManifold → Type _)) (n := (r : ℕ∞ω))
    let Xr := restrictVectorField (le_top : r ≤ ⊤) stepOneVectorField
    let γ : ℝ → Cₛ^(r : ℕ∞ω)⟮suspensionModel; suspensionModelSpace,
        (TangentSpace suspensionModel : SuspensionManifold → Type _)⟯ :=
      fun t ↦ (1 - t) • evenPowVectorField stepOneSingularity Xr 0 +
        t • evenPowVectorField stepOneSingularity Xr 1
    γ '' Ico (0 : ℝ) 1 ⊆ mainChaoticFamily r ∧
      γ '' Ico (0 : ℝ) 1 ⊆ chaoticStatTrivialSet hr ∧
      IsConnected (γ '' Ico (0 : ℝ) 1) ∧
      coveringDim ↥(γ '' Ico (0 : ℝ) 1) ≤ 1 ∧
      coveringDim ↥(γ '' Ico (0 : ℝ) 1) ≠ ⊤ := by
  intro _ Xr γ
  have _ : IsTopologicalAddGroup Cₛ^(r : ℕ∞ω)⟮suspensionModel; suspensionModelSpace,
      (TangentSpace suspensionModel : SuspensionManifold → Type _)⟯ :=
    isTopologicalAddGroup_canonicalTopology
  have _ : ContinuousSMul ℝ Cₛ^(r : ℕ∞ω)⟮suspensionModel; suspensionModelSpace,
      (TangentSpace suspensionModel : SuspensionManifold → Type _)⟯ :=
    continuousSMul_canonicalTopology
  have _ : T2Space Cₛ^(r : ℕ∞ω)⟮suspensionModel; suspensionModelSpace,
      (TangentSpace suspensionModel : SuspensionManifold → Type _)⟯ :=
    t2Space_canonicalTopology
  have hcont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hp : (toFlow Xr hr).stationarySet = {stepOneSingularity} := by
    rw [toFlow_restrictVectorField hr (le_top : r ≤ ⊤) stepOneVectorField]
    exact isTopChaoticStatTrivial_stepOneVectorField.2.1
  have hdim : 1 ≤ Module.finrank ℝ suspensionModelSpace := by
    rw [finrank_suspensionModelSpace]; norm_num
  have hli := linearIndependent_evenPowVectorField hr hdim hp
  have h01_ne : evenPowVectorField stepOneSingularity Xr 0 ≠
      evenPowVectorField stepOneSingularity Xr 1 := hli.injective.ne (by decide)
  have hinj : Injective γ := fun t₁ t₂ heq ↦ by
    have hdiff : (t₁ - t₂) • (evenPowVectorField stepOneSingularity Xr 1 -
        evenPowVectorField stepOneSingularity Xr 0) = 0 := by
      have h0 : γ t₁ - γ t₂ = 0 := sub_eq_zero.mpr heq
      dsimp only [γ] at h0 ⊢
      rw [← h0]
      module
    have hne : evenPowVectorField stepOneSingularity Xr 1 -
        evenPowVectorField stepOneSingularity Xr 0 ≠ 0 := sub_ne_zero.mpr h01_ne.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne)
  have hsub_main : γ '' Ico (0 : ℝ) 1 ⊆ mainChaoticFamily r := by
    have h0 := evenPowVectorField_mem_mainChaoticFamily r 0
    have h1 := evenPowVectorField_mem_mainChaoticFamily r 1
    rw [mainChaoticFamily_def, connectedChaoticFamily_def] at h0 h1 ⊢
    rintro _ ⟨t, ht, rfl⟩
    exact convex_convexHull ℝ _ h0 h1 (sub_nonneg.mpr ht.2.le) ht.1 (sub_add_cancel 1 t)
  have hconn_ico : IsConnected (Ico (0 : ℝ) 1) := isConnected_Ico (by norm_num)
  obtain ⟨hdim_le, hdim_ne⟩ :=
    coveringDim_continuousOn_injOn_Ico_le_one hcont.continuousOn (hinj.injOn)
  exact ⟨hsub_main, hsub_main.trans (mainTheorem_on_suspensionManifold hr).1,
    hconn_ico.image γ hcont.continuousOn, hdim_le, hdim_ne⟩

end ErrataWitnesses

end Papers.arxiv_2408_00285

end
