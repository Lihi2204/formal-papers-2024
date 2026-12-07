module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Jan Schwientek, Katrin Teichert, Karl-Heinz Küfer, "Multicriteria Adjustable
   Robustness", arXiv:2406.07959, https://arxiv.org/abs/2406.07959. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.SetInvariance
public import PaperLib.Optimization.Multiobjective.StrictEfficiency

/-!
# Multicriteria Robust Optimization Efficiency and Set Preorders (Section 2)

Formalization of Section 2 of *Multicriteria Adjustable Robustness* (`arXiv:2406.07959v1`,
Halser et al.), covering the multicriteria robust optimization (`MRO`) feasible set, the
point-based worst-case objective, all eleven `MRO` efficiency concepts of Definition 3, their
implication hierarchy, and the set-preorder and singleton weight properties of Remarks 5 and 6.

## Main declarations

- **MRO feasible set and point-based objective**: `mroFeasibleSet`, `mroPointBasedObj`,
  `exists_mem_eq_mroPointBasedObj`, `le_mroPointBasedObj_of_isCompact`.
- **MRO efficiency predicates (Definition 3)**: `IsStrictlyPointBasedMroEfficient`,
  `IsPointBasedMroEfficient`, `IsWeaklyPointBasedMroEfficient`,
  `IsStrictlyFlimsyRobustEfficient`, `IsFlimsyRobustEfficient`, `IsWeaklyFlimsyRobustEfficient`,
  `IsStrictlyHighlyRobustEfficient`, `IsHighlyRobustEfficient`, `IsWeaklyHighlyRobustEfficient`,
  `IsStrictlyMultiScenarioEfficient`, `IsMultiScenarioEfficient`.
- **Set preorders and singleton scalarization (Remarks 5–6)**: `setOrderSpec_isPreorder_fin`,
  `setScalarMinLe_singleton_of_mem_semiPosCone`, `setScalarMinLt_singleton_of_mem_semiPosCone`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2406.07959v1`, Section 2):

- Section 2.1 (Eq. (MUO), Definition 1, Definition 2): uses
  `Multiobjective.StronglyDominates`, `Multiobjective.IsStrictlyEfficient`,
  `Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`, `Multiobjective.paretoSet`,
  `Multiobjective.paretoFront`, `Multiobjective.maxNondominatedSet`, `Multiobjective.nonnegCone`,
  `Multiobjective.semiPosCone`, `Multiobjective.posCone`, `Multiobjective.FnWeaklyDominatesOn`, and
  `Multiobjective.FnDominatesOn`.
- Section 2.2 (Eq. (MRO), Definition 3): `mroFeasibleSet`,
  `mroPointBasedObj`, `IsStrictlyPointBasedMroEfficient`, `IsPointBasedMroEfficient`,
  `IsWeaklyPointBasedMroEfficient`, `IsStrictlyFlimsyRobustEfficient`, `IsFlimsyRobustEfficient`,
  `IsWeaklyFlimsyRobustEfficient`, `IsStrictlyHighlyRobustEfficient`, `IsHighlyRobustEfficient`,
  `IsWeaklyHighlyRobustEfficient`, `IsStrictlyMultiScenarioEfficient`,
  `IsMultiScenarioEfficient`, and their implication lemmas.
- Section 2.3 (Definition 4, Remark 5, Remark 6):
  `Multiobjective.SetOrderSpec`, `setOrderSpec_isPreorder_fin`,
  `setScalarMinLe_singleton_of_mem_semiPosCone`, `setScalarMinLt_singleton_of_mem_semiPosCone`.
-/

public section

namespace Papers.arxiv_2406_07959

open Multiobjective

private lemma forall_ne_iff_of_not_self {X : Type*} {S : Set X} {P : X → Prop} {x : X}
    (hself : ¬ P x) : (∀ x' ∈ S, ¬ P x') ↔ (∀ x' ∈ S, x' ≠ x → ¬ P x') :=
  ⟨fun h x' hx' _ ↦ h x' hx', fun h x' hx' hP ↦
    (em (x' = x)).elim (fun heq ↦ hself (heq ▸ hP)) (fun hne ↦ h x' hx' hne hP)⟩

/-! ### Section 2.2: Multicriteria robust optimization (MRO) -/

section MroFeasible

/-- The robust feasible set `⋂ u ∈ U, X_u u` of decisions feasible for every `u ∈ U`. -/
@[expose]
def mroFeasibleSet {X Ω : Type*} (U : Set Ω) (X_u : Ω → Set X) : Set X := ⋂ u ∈ U, X_u u

theorem mroFeasibleSet_def {X Ω : Type*} (U : Set Ω) (X_u : Ω → Set X) :
    mroFeasibleSet U X_u = ⋂ u ∈ U, X_u u := rfl

@[simp, grind =]
theorem mem_mroFeasibleSet_iff {X Ω : Type*} {U : Set Ω} {X_u : Ω → Set X} {x : X} :
    x ∈ mroFeasibleSet U X_u ↔ ∀ u ∈ U, x ∈ X_u u := by
  simp only [mroFeasibleSet_def, Set.mem_iInter₂]

/-- When `U` is nonempty and `X_u` is constantly `S`, `mroFeasibleSet U (fun _ ↦ S) = S`. -/
theorem mroFeasibleSet_const {X Ω : Type*} {U : Set Ω} (hU : U.Nonempty) (S : Set X) :
    mroFeasibleSet U (fun _ ↦ S) = S := by
  ext x; obtain ⟨u₀, hu₀⟩ := hU; simp only [mem_mroFeasibleSet_iff]
  exact ⟨fun h ↦ h u₀ hu₀, fun hx _ _ ↦ hx⟩

/-- Antitonicity of `mroFeasibleSet` under enlargement of the uncertainty set `U`. -/
theorem mroFeasibleSet_anti {X Ω : Type*} {U₁ U₂ : Set Ω} (hU : U₁ ⊆ U₂) (X_u : Ω → Set X) :
    mroFeasibleSet U₂ X_u ⊆ mroFeasibleSet U₁ X_u :=
  fun _ hx ↦ mem_mroFeasibleSet_iff.mpr fun u hu ↦ mem_mroFeasibleSet_iff.mp hx u (hU hu)

end MroFeasible

section MroPointBased

/-- Point-based MRO worst-case objective map `x i ↦ sSup ((fun u ↦ g x u i) '' U)`. Guarded
bounds and attainment lemmas require `BddAbove` / compactness with `U.Nonempty`. -/
@[expose]
noncomputable def mroPointBasedObj {X Ω ι : Type*} (U : Set Ω) (g : X → Ω → ι → ℝ)
    (x : X) (i : ι) : ℝ :=
  sSup ((fun u ↦ g x u i) '' U)

theorem mroPointBasedObj_def {X Ω ι : Type*} (U : Set Ω) (g : X → Ω → ι → ℝ) :
    mroPointBasedObj U g = fun x i ↦ sSup ((fun u ↦ g x u i) '' U) := rfl

@[simp, grind =]
theorem mroPointBasedObj_apply {X Ω ι : Type*} (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X)
    (i : ι) : mroPointBasedObj U g x i = sSup ((fun u ↦ g x u i) '' U) := rfl

/-- Guarded upper bound `g x u i ≤ mroPointBasedObj U g x i` when the image is bounded above. -/
theorem le_mroPointBasedObj_of_mem {X Ω ι : Type*} {U : Set Ω} {g : X → Ω → ι → ℝ} {x : X}
    {i : ι} (hbdd : BddAbove ((fun u ↦ g x u i) '' U)) {u : Ω} (hu : u ∈ U) :
    g x u i ≤ mroPointBasedObj U g x i := le_csSup hbdd ⟨u, hu, rfl⟩

/-- Guarded characterization of `mroPointBasedObj U g x i ≤ r` for nonempty bounded-above `U`. -/
theorem mroPointBasedObj_le_iff {X Ω ι : Type*} {U : Set Ω} {g : X → Ω → ι → ℝ} {x : X}
    {i : ι} (hU : U.Nonempty) (hbdd : BddAbove ((fun u ↦ g x u i) '' U)) {r : ℝ} :
    mroPointBasedObj U g x i ≤ r ↔ ∀ u ∈ U, g x u i ≤ r := by
  refine ⟨fun h u hu ↦ (le_mroPointBasedObj_of_mem hbdd hu).trans h,
    fun h ↦ csSup_le (hU.image _) ?_⟩
  rintro _ ⟨u, hu, rfl⟩; exact h u hu

/-- Attainment of `mroPointBasedObj U g x i` on a nonempty compact `U` under continuity. -/
theorem exists_mem_eq_mroPointBasedObj {X Ω ι : Type*} [TopologicalSpace Ω] {U : Set Ω}
    {g : X → Ω → ι → ℝ} {x : X} {i : ι} (hU : IsCompact U) (hne : U.Nonempty)
    (hg : ContinuousOn (fun u ↦ g x u i) U) : ∃ u ∈ U, g x u i = mroPointBasedObj U g x i :=
  (hU.image_of_continuousOn hg).sSup_mem (hne.image _)

/-- On compact `U` with continuous `u ↦ g x u i`, `g x u i ≤ mroPointBasedObj U g x i`. -/
theorem le_mroPointBasedObj_of_isCompact {X Ω ι : Type*} [TopologicalSpace Ω] {U : Set Ω}
    {g : X → Ω → ι → ℝ} {x : X} {i : ι} (hU : IsCompact U)
    (hg : ContinuousOn (fun u ↦ g x u i) U) {u : Ω} (hu : u ∈ U) :
    g x u i ≤ mroPointBasedObj U g x i :=
  le_mroPointBasedObj_of_mem (hU.image_of_continuousOn hg).bddAbove hu

@[simp]
theorem mroPointBasedObj_singleton {X Ω ι : Type*} (u₀ : Ω) (g : X → Ω → ι → ℝ) (x : X) :
    mroPointBasedObj {u₀} g x = g x u₀ := by ext i; simp

end MroPointBased

section MroDefs

variable {X Ω ι : Type*}

/-- `x` is strictly point-based robust min-max efficient on `(S, U)` for `g`. -/
@[expose]
def IsStrictlyPointBasedMroEfficient (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ)
    (x : X) : Prop :=
  IsStrictlyEfficient S (mroPointBasedObj U g) x

theorem isStrictlyPointBasedMroEfficient_def (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ)
    (x : X) :
    IsStrictlyPointBasedMroEfficient S U g x = IsStrictlyEfficient S (mroPointBasedObj U g) x := rfl

@[simp, grind =]
theorem isStrictlyPointBasedMroEfficient_iff {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ}
    {x : X} :
    IsStrictlyPointBasedMroEfficient S U g x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ mroPointBasedObj U g x' ≤ mroPointBasedObj U g x := Iff.rfl

/-- `x` is point-based robust min-max efficient on `(S, U)` for `g`. -/
@[expose]
def IsPointBasedMroEfficient (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) : Prop :=
  IsEfficient S (mroPointBasedObj U g) x

theorem isPointBasedMroEfficient_def (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) :
    IsPointBasedMroEfficient S U g x = IsEfficient S (mroPointBasedObj U g) x := rfl

@[simp, grind =]
theorem isPointBasedMroEfficient_iff {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ} {x : X} :
    IsPointBasedMroEfficient S U g x ↔
      x ∈ S ∧ ∀ x' ∈ S, ¬ mroPointBasedObj U g x' < mroPointBasedObj U g x := Iff.rfl

/-- Non-equal feasible-comparison form of `IsPointBasedMroEfficient`. -/
theorem isPointBasedMroEfficient_iff_ne {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ} {x : X} :
    IsPointBasedMroEfficient S U g x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ mroPointBasedObj U g x' < mroPointBasedObj U g x :=
  and_congr_right fun _ ↦ forall_ne_iff_of_not_self (lt_irrefl _)

/-- `x` is weakly point-based robust min-max efficient on `(S, U)` for `g`. -/
@[expose]
def IsWeaklyPointBasedMroEfficient (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) :
    Prop :=
  IsWeaklyEfficient S (mroPointBasedObj U g) x

theorem isWeaklyPointBasedMroEfficient_def (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ)
    (x : X) :
    IsWeaklyPointBasedMroEfficient S U g x = IsWeaklyEfficient S (mroPointBasedObj U g) x := rfl

@[simp, grind =]
theorem isWeaklyPointBasedMroEfficient_iff {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ}
    {x : X} :
    IsWeaklyPointBasedMroEfficient S U g x ↔
      x ∈ S ∧ ∀ x' ∈ S, ¬ StronglyDominates (mroPointBasedObj U g x') (mroPointBasedObj U g x) :=
  Iff.rfl

/-- On `[Nonempty ι]`, non-equal form of `IsWeaklyPointBasedMroEfficient`. -/
theorem isWeaklyPointBasedMroEfficient_iff_ne [Nonempty ι] {S : Set X} {U : Set Ω}
    {g : X → Ω → ι → ℝ} {x : X} :
    IsWeaklyPointBasedMroEfficient S U g x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ StronglyDominates (mroPointBasedObj U g x') (mroPointBasedObj U g x) :=
  and_congr_right fun _ ↦ forall_ne_iff_of_not_self (StronglyDominates.irrefl _)

/-- `x` is strictly flimsy robust efficient on `(S, U)` for `g`. -/
@[expose]
def IsStrictlyFlimsyRobustEfficient (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) :
    Prop :=
  x ∈ S ∧ ∃ u ∈ U, IsStrictlyEfficient S (fun x' ↦ g x' u) x

theorem isStrictlyFlimsyRobustEfficient_def (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ)
    (x : X) :
    IsStrictlyFlimsyRobustEfficient S U g x =
      (x ∈ S ∧ ∃ u ∈ U, IsStrictlyEfficient S (fun x' ↦ g x' u) x) := rfl

@[simp, grind =]
theorem isStrictlyFlimsyRobustEfficient_iff {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ}
    {x : X} :
    IsStrictlyFlimsyRobustEfficient S U g x ↔
      x ∈ S ∧ ∃ u ∈ U, ∀ x' ∈ S, x' ≠ x → ¬ g x' u ≤ g x u :=
  and_congr_right fun hx ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- `x` is flimsy robust efficient on `(S, U)` for `g`. -/
@[expose]
def IsFlimsyRobustEfficient (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∃ u ∈ U, IsEfficient S (fun x' ↦ g x' u) x

theorem isFlimsyRobustEfficient_def (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) :
    IsFlimsyRobustEfficient S U g x =
      (x ∈ S ∧ ∃ u ∈ U, IsEfficient S (fun x' ↦ g x' u) x) := rfl

@[simp, grind =]
theorem isFlimsyRobustEfficient_iff {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ} {x : X} :
    IsFlimsyRobustEfficient S U g x ↔
      x ∈ S ∧ ∃ u ∈ U, ∀ x' ∈ S, x' ≠ x → ¬ g x' u < g x u :=
  and_congr_right fun hx ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ (forall_ne_iff_of_not_self (S := S) (P := fun x' ↦ g x' _ < g x _)
        (lt_irrefl _)).mp h.2,
      fun h ↦ ⟨hx, (forall_ne_iff_of_not_self (S := S) (P := fun x' ↦ g x' _ < g x _)
        (lt_irrefl _)).mpr h⟩⟩

/-- `x` is weakly flimsy robust efficient on `(S, U)` for `g`. -/
@[expose]
def IsWeaklyFlimsyRobustEfficient (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∃ u ∈ U, IsWeaklyEfficient S (fun x' ↦ g x' u) x

theorem isWeaklyFlimsyRobustEfficient_def (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ)
    (x : X) :
    IsWeaklyFlimsyRobustEfficient S U g x =
      (x ∈ S ∧ ∃ u ∈ U, IsWeaklyEfficient S (fun x' ↦ g x' u) x) := rfl

@[simp, grind =]
theorem isWeaklyFlimsyRobustEfficient_iff {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ}
    {x : X} :
    IsWeaklyFlimsyRobustEfficient S U g x ↔
      x ∈ S ∧ ∃ u ∈ U, ∀ x' ∈ S, ¬ StronglyDominates (g x' u) (g x u) :=
  and_congr_right fun hx ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- On `[Nonempty ι]`, non-equal form of `IsWeaklyFlimsyRobustEfficient`. -/
theorem isWeaklyFlimsyRobustEfficient_iff_ne [Nonempty ι] {S : Set X} {U : Set Ω}
    {g : X → Ω → ι → ℝ} {x : X} :
    IsWeaklyFlimsyRobustEfficient S U g x ↔
      x ∈ S ∧ ∃ u ∈ U, ∀ x' ∈ S, x' ≠ x → ¬ StronglyDominates (g x' u) (g x u) :=
  isWeaklyFlimsyRobustEfficient_iff.trans
    (and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      forall_ne_iff_of_not_self (StronglyDominates.irrefl _))

/-- `x` is strictly highly robust efficient on `(S, U)` for `g`. -/
@[expose]
def IsStrictlyHighlyRobustEfficient (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) :
    Prop :=
  x ∈ S ∧ ∀ u ∈ U, IsStrictlyEfficient S (fun x' ↦ g x' u) x

theorem isStrictlyHighlyRobustEfficient_def (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ)
    (x : X) :
    IsStrictlyHighlyRobustEfficient S U g x =
      (x ∈ S ∧ ∀ u ∈ U, IsStrictlyEfficient S (fun x' ↦ g x' u) x) := rfl

@[simp, grind =]
theorem isStrictlyHighlyRobustEfficient_iff {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ}
    {x : X} :
    IsStrictlyHighlyRobustEfficient S U g x ↔
      x ∈ S ∧ ∀ u ∈ U, ∀ x' ∈ S, x' ≠ x → ¬ g x' u ≤ g x u :=
  and_congr_right fun hx ↦ forall₂_congr fun _ _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- `x` is highly robust efficient on `(S, U)` for `g`. -/
@[expose]
def IsHighlyRobustEfficient (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ u ∈ U, IsEfficient S (fun x' ↦ g x' u) x

theorem isHighlyRobustEfficient_def (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) :
    IsHighlyRobustEfficient S U g x =
      (x ∈ S ∧ ∀ u ∈ U, IsEfficient S (fun x' ↦ g x' u) x) := rfl

@[simp, grind =]
theorem isHighlyRobustEfficient_iff {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ} {x : X} :
    IsHighlyRobustEfficient S U g x ↔
      x ∈ S ∧ ∀ u ∈ U, ∀ x' ∈ S, x' ≠ x → ¬ g x' u < g x u :=
  and_congr_right fun hx ↦ forall₂_congr fun _ _ ↦
    ⟨fun h ↦ (forall_ne_iff_of_not_self (S := S) (P := fun x' ↦ g x' _ < g x _)
        (lt_irrefl _)).mp h.2,
      fun h ↦ ⟨hx, (forall_ne_iff_of_not_self (S := S) (P := fun x' ↦ g x' _ < g x _)
        (lt_irrefl _)).mpr h⟩⟩

/-- `x` is weakly highly robust efficient on `(S, U)` for `g`. -/
@[expose]
def IsWeaklyHighlyRobustEfficient (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ u ∈ U, IsWeaklyEfficient S (fun x' ↦ g x' u) x

theorem isWeaklyHighlyRobustEfficient_def (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ)
    (x : X) :
    IsWeaklyHighlyRobustEfficient S U g x =
      (x ∈ S ∧ ∀ u ∈ U, IsWeaklyEfficient S (fun x' ↦ g x' u) x) := rfl

@[simp, grind =]
theorem isWeaklyHighlyRobustEfficient_iff {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ}
    {x : X} :
    IsWeaklyHighlyRobustEfficient S U g x ↔
      x ∈ S ∧ ∀ u ∈ U, ∀ x' ∈ S, ¬ StronglyDominates (g x' u) (g x u) :=
  and_congr_right fun hx ↦ forall₂_congr fun _ _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- On `[Nonempty ι]`, non-equal form of `IsWeaklyHighlyRobustEfficient`. -/
theorem isWeaklyHighlyRobustEfficient_iff_ne [Nonempty ι] {S : Set X} {U : Set Ω}
    {g : X → Ω → ι → ℝ} {x : X} :
    IsWeaklyHighlyRobustEfficient S U g x ↔
      x ∈ S ∧ ∀ u ∈ U, ∀ x' ∈ S, x' ≠ x → ¬ StronglyDominates (g x' u) (g x u) :=
  isWeaklyHighlyRobustEfficient_iff.trans
    (and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
      forall_ne_iff_of_not_self (StronglyDominates.irrefl _))

/-- `x` is strictly multi-scenario efficient on `(S, U)` for `g`. -/
@[expose]
def IsStrictlyMultiScenarioEfficient (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) :
    Prop :=
  x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ FnWeaklyDominatesOn U (g x') (g x)

theorem isStrictlyMultiScenarioEfficient_def (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ)
    (x : X) :
    IsStrictlyMultiScenarioEfficient S U g x =
      (x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ FnWeaklyDominatesOn U (g x') (g x)) := rfl

@[simp, grind =]
theorem isStrictlyMultiScenarioEfficient_iff {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ}
    {x : X} :
    IsStrictlyMultiScenarioEfficient S U g x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ FnWeaklyDominatesOn U (g x') (g x) := Iff.rfl

/-- `x` is multi-scenario efficient on `(S, U)` for `g`. -/
@[expose]
def IsMultiScenarioEfficient (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ FnDominatesOn U (g x') (g x)

theorem isMultiScenarioEfficient_def (S : Set X) (U : Set Ω) (g : X → Ω → ι → ℝ) (x : X) :
    IsMultiScenarioEfficient S U g x =
      (x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ FnDominatesOn U (g x') (g x)) := rfl

@[simp, grind =]
theorem isMultiScenarioEfficient_iff {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ} {x : X} :
    IsMultiScenarioEfficient S U g x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ FnDominatesOn U (g x') (g x) := Iff.rfl

/-- Equivalent form of `IsMultiScenarioEfficient` dropping `x' ≠ x`. -/
theorem isMultiScenarioEfficient_iff_forall {S : Set X} {U : Set Ω} {g : X → Ω → ι → ℝ}
    {x : X} :
    IsMultiScenarioEfficient S U g x ↔ x ∈ S ∧ ∀ x' ∈ S, ¬ FnDominatesOn U (g x') (g x) :=
  and_congr_right fun _ ↦ (forall_ne_iff_of_not_self
    (fun ⟨_, _, _, hlt⟩ ↦ lt_irrefl _ hlt)).symm

/-- Strict flimsy robust efficiency implies flimsy robust efficiency. -/
theorem IsStrictlyFlimsyRobustEfficient.isFlimsyRobustEfficient {S : Set X} {U : Set Ω}
    {g : X → Ω → ι → ℝ} {x : X} (h : IsStrictlyFlimsyRobustEfficient S U g x) :
    IsFlimsyRobustEfficient S U g x :=
  let ⟨hx, u, hu, hs⟩ := h; ⟨hx, u, hu, hs.isEfficient⟩

/-- On `[Nonempty ι]`, flimsy robust efficiency implies weak flimsy robust efficiency. -/
theorem IsFlimsyRobustEfficient.isWeaklyFlimsyRobustEfficient [Nonempty ι] {S : Set X}
    {U : Set Ω} {g : X → Ω → ι → ℝ} {x : X} (h : IsFlimsyRobustEfficient S U g x) :
    IsWeaklyFlimsyRobustEfficient S U g x :=
  let ⟨hx, u, hu, he⟩ := h; ⟨hx, u, hu, he.isWeaklyEfficient⟩

/-- Strict highly robust efficiency implies highly robust efficiency. -/
theorem IsStrictlyHighlyRobustEfficient.isHighlyRobustEfficient {S : Set X} {U : Set Ω}
    {g : X → Ω → ι → ℝ} {x : X} (h : IsStrictlyHighlyRobustEfficient S U g x) :
    IsHighlyRobustEfficient S U g x :=
  ⟨h.1, fun u hu ↦ (h.2 u hu).isEfficient⟩

/-- On `[Nonempty ι]`, highly robust efficiency implies weak highly robust efficiency. -/
theorem IsHighlyRobustEfficient.isWeaklyHighlyRobustEfficient [Nonempty ι] {S : Set X}
    {U : Set Ω} {g : X → Ω → ι → ℝ} {x : X} (h : IsHighlyRobustEfficient S U g x) :
    IsWeaklyHighlyRobustEfficient S U g x :=
  ⟨h.1, fun u hu ↦ (h.2 u hu).isWeaklyEfficient⟩

/-- Strict multi-scenario efficiency implies multi-scenario efficiency. -/
theorem IsStrictlyMultiScenarioEfficient.isMultiScenarioEfficient {S : Set X} {U : Set Ω}
    {g : X → Ω → ι → ℝ} {x : X} (h : IsStrictlyMultiScenarioEfficient S U g x) :
    IsMultiScenarioEfficient S U g x :=
  ⟨h.1, fun _ hx' hne hdom ↦ h.2 _ hx' hne hdom.fnWeaklyDominatesOn⟩

/-- When `U` is nonempty, strict highly robust efficiency implies strict multi-scenario
efficiency. -/
theorem IsStrictlyHighlyRobustEfficient.isStrictlyMultiScenarioEfficient {S : Set X}
    {U : Set Ω} (hU : U.Nonempty) {g : X → Ω → ι → ℝ} {x : X}
    (h : IsStrictlyHighlyRobustEfficient S U g x) :
    IsStrictlyMultiScenarioEfficient S U g x :=
  let ⟨u₀, hu₀⟩ := hU
  ⟨h.1, fun _ hx' hne hdom ↦ (h.2 u₀ hu₀).not_le hx' hne (hdom u₀ hu₀)⟩

end MroDefs

/-! ### Section 2.3: Set relations and singleton weight implications -/

section SetOrderRemarks

/-- Remark 5: every `s : SetOrderSpec (Fin n)` induces a preorder `s.le` on
`Set (Fin n → ℝ)`. -/
theorem setOrderSpec_isPreorder_fin (n : ℕ) (s : SetOrderSpec (Fin n)) :
    IsPreorder (Set (Fin n → ℝ)) s.le := instIsPreorderSetOrderSpecLe s

/-- Remark 6 (non-strict): for `w ∈ semiPosCone ι`, `a ≤ b` implies `SetScalarMinLe w {a} {b}`. -/
theorem setScalarMinLe_singleton_of_mem_semiPosCone {ι : Type*} [Fintype ι] {w a b : ι → ℝ}
    (hw : w ∈ semiPosCone ι) (hab : a ≤ b) : SetScalarMinLe w {a} {b} :=
  setScalarMinLe_singleton_of_zero_lt (mem_semiPosCone_iff.mp hw) hab

/-- Remark 6 (strict): for `w ∈ semiPosCone ι`, `StronglyDominates a b` implies
`SetScalarMinLt w {a} {b}`. -/
theorem setScalarMinLt_singleton_of_mem_semiPosCone {ι : Type*} [Fintype ι] {w a b : ι → ℝ}
    (hw : w ∈ semiPosCone ι) (hab : StronglyDominates a b) : SetScalarMinLt w {a} {b} :=
  setScalarMinLt_singleton_of_stronglyDominates (mem_semiPosCone_iff.mp hw) hab

end SetOrderRemarks

end Papers.arxiv_2406_07959
