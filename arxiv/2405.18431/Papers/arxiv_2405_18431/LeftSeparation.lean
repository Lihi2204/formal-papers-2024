module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Inamdar, "A Ramsey theorem for the
   reals", arXiv:2405.18431, https://arxiv.org/abs/2405.18431. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.IteratedProperForcing.CountableClub
public import PaperLib.Topology.Metrizable.DenseMetrizable
public import PaperLib.Topology.Order.SuslinLine.Defs
public import PaperLib.Topology.SelectionPrinciples.StarCovering

import PaperLib.Topology.Compactness.Michael
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Bases

/-!
# Point-Countable Bases, Left-Separated Spaces, and Fleissner's Characterizations

This module formalizes regularity, point-countable bases, left-separated spaces, and Fleissner's
topological and metric characterizations of left-separation, under standard Lean axioms.

## Main declarations

- `HasPointCountableBasis`, `hasPointCountableBasis_def`, `hasPointCountableBasis_iff`:
  topological spaces admitting a point-countable basis, with bridges to `PointCountable`,
  heredity to subspaces (`HasPointCountableBasis.subtype`), `FirstCountableTopology`,
  second-countable spaces, and pseudometric/metric/pseudometrizable/metrizable spaces (via
  $\sigma$-locally finite bases).
- `IsLeftSeparated`, `isLeftSeparated_def`, `isLeftSeparated_iff`: left-separated topological
  spaces (admitting a well-ordering whose strict initial segments are closed), with countable
  $T_1$ sufficiency, second-countable countability (`IsLeftSeparated.countable_of_secondCountable`),
  the real-subset corollary `not_isLeftSeparated_uncountable_real_subset`, and bridges to
  `TopologicalSpace.IsLeftSeparatedSpace` for countable $T_1$ spaces and spaces with a
  point-countable basis.
- `not_isLeftSeparated_iff_isStationary_closure_sdiff`: Fleissner's theorem characterizing
  non-left-separation of a $T_1$ space with a point-countable basis by stationarity of
  $\{M \in [X]^{\le\omega} \mid \overline{M} \setminus M \neq \emptyset\}$.
- `isLeftSeparated_iff_isSigmaDiscreteSubspace`: Fleissner's metric characterization identifying
  left-separated metric spaces with $\sigma$-discrete metric spaces.

## Source correspondence

- `main.tex` (`arXiv:2405.18431`):
  - `\label{defnclassofspaces}` (`main.tex:217-223`):
    `regularSpace_iff_exists_disjoint_isOpen_of_isClosed`, `HasPointCountableBasis`,
    `IsLeftSeparated`.
  - Fleissner metric characterization (`main.tex:237-244`):
    `isLeftSeparated_iff_isSigmaDiscreteSubspace`,
    `isLeftSeparatedSpace_iff_isSigmaDiscreteSubspace`.
  - `\label{fleissnertheorem}` (`main.tex:506-508`):
    `not_isLeftSeparated_iff_isStationary_closure_sdiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18431

open Filter Function Set TopologicalSpace Topology
open scoped Cardinal

/-! ### Regularity and point-countable bases -/

section PointCountableBasis

/-- Equivalence between Mathlib's `RegularSpace` and the disjoint-open-neighborhood separation
of a closed set and an external point. -/
theorem regularSpace_iff_exists_disjoint_isOpen_of_isClosed (X : Type*) [TopologicalSpace X] :
    RegularSpace X ↔
      ∀ {C : Set X} {x : X}, IsClosed C → x ∉ C →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ C ⊆ U ∧ x ∈ V ∧ Disjoint U V := by
  constructor
  · intro _ C x hC hxC
    obtain ⟨U₀, hU₀, V₀, hV₀, hdisj⟩ :=
      Filter.disjoint_iff.mp (RegularSpace.regular hC hxC)
    refine ⟨interior U₀, interior V₀, isOpen_interior, isOpen_interior,
      subset_interior_iff_mem_nhdsSet.mpr hU₀, mem_interior_iff_mem_nhds.mpr hV₀, ?_⟩
    exact hdisj.mono interior_subset interior_subset
  · intro h
    refine ⟨fun {C x} hC hxC ↦ ?_⟩
    obtain ⟨U, V, hUo, hVo, hCU, hxV, hdisj⟩ := h hC hxC
    exact Filter.disjoint_iff.mpr ⟨U, hUo.mem_nhdsSet.mpr hCU, V, hVo.mem_nhds hxV, hdisj⟩

/-- A topological space $X$ has a *point-countable basis* if it has a topological basis
$\mathcal{B}$ such that $\{U \in \mathcal{B} \mid x \in U\}$ is countable for every $x \in X$. -/
def HasPointCountableBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ ℬ : Set (Set X), IsTopologicalBasis ℬ ∧ ∀ x : X, {U ∈ ℬ | x ∈ U}.Countable

/-- Definitional unfolding of `HasPointCountableBasis`. -/
lemma hasPointCountableBasis_def (X : Type*) [TopologicalSpace X] :
    HasPointCountableBasis X =
      (∃ ℬ : Set (Set X), IsTopologicalBasis ℬ ∧ ∀ x : X, {U ∈ ℬ | x ∈ U}.Countable) := by
  rfl

/-- Unfolding characterization of `HasPointCountableBasis`. -/
@[simp]
lemma hasPointCountableBasis_iff {X : Type*} [TopologicalSpace X] :
    HasPointCountableBasis X ↔
      ∃ ℬ : Set (Set X), IsTopologicalBasis ℬ ∧ ∀ x : X, {U ∈ ℬ | x ∈ U}.Countable := by
  exact Iff.rfl

/-- Bridge between set-comprehension point-countability of a family of sets $\mathcal{B}$ and
`PointCountable` on the subtype coercion `fun U : ℬ ↦ (U : Set X)`. -/
lemma pointCountable_coe_iff {X : Type*} (ℬ : Set (Set X)) :
    PointCountable (fun U : ℬ ↦ (U : Set X)) ↔ ∀ x : X, {U ∈ ℬ | x ∈ U}.Countable := by
  refine forall_congr' fun x ↦ ?_
  have himg : Subtype.val '' {U : ℬ | x ∈ (U : Set X)} = {U ∈ ℬ | x ∈ U} := by
    ext U
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hU, hxU⟩ ↦ ⟨hU, hxU⟩, fun ⟨hU, hxU⟩ ↦ ⟨hU, hxU⟩⟩
  refine ⟨fun h ↦ himg ▸ h.image Subtype.val, fun h ↦ ?_⟩
  refine (h.preimage Subtype.val_injective).mono fun U hU ↦ ?_
  exact ⟨U.2, hU⟩

/-- Characterization of `HasPointCountableBasis` using `PointCountable`. -/
theorem hasPointCountableBasis_iff_pointCountable (X : Type*) [TopologicalSpace X] :
    HasPointCountableBasis X ↔
      ∃ ℬ : Set (Set X), IsTopologicalBasis ℬ ∧ PointCountable (fun U : ℬ ↦ (U : Set X)) := by
  simp only [hasPointCountableBasis_iff, pointCountable_coe_iff]

/-- Having a point-countable basis is hereditary to arbitrary subspaces. -/
theorem HasPointCountableBasis.subtype {X : Type*} [TopologicalSpace X]
    (h : HasPointCountableBasis X) (S : Set X) : HasPointCountableBasis S := by
  obtain ⟨ℬ, hℬ, hℬ_cnt⟩ := hasPointCountableBasis_iff.mp h
  let ℬS : Set (Set S) := (fun U : Set X ↦ (Subtype.val ⁻¹' U : Set S)) '' ℬ
  refine hasPointCountableBasis_iff.mpr ⟨ℬS, ?_, fun y ↦ ?_⟩
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact (hℬ.isOpen hU).preimage continuous_subtype_val
    · intro y V hyV hVo
      obtain ⟨W, hWo, hWV⟩ := isOpen_induced_iff.mp hVo
      have hyW : y.1 ∈ W := by
        change y ∈ Subtype.val ⁻¹' W
        rwa [hWV]
      obtain ⟨U, hUℬ, hyU, hUW⟩ := hℬ.exists_subset_of_mem_open hyW hWo
      refine ⟨Subtype.val ⁻¹' U, mem_image_of_mem _ hUℬ, hyU, fun z hz ↦ ?_⟩
      have hzW : z ∈ Subtype.val ⁻¹' W := hUW hz
      rwa [hWV] at hzW
  · have hsub : {V ∈ ℬS | y ∈ V} ⊆
        (fun U : Set X ↦ (Subtype.val ⁻¹' U : Set S)) '' {U ∈ ℬ | y.1 ∈ U} := by
      rintro V ⟨⟨U, hUℬ, rfl⟩, hyU⟩
      exact ⟨U, ⟨hUℬ, hyU⟩, rfl⟩
    exact ((hℬ_cnt y.1).image _).mono hsub

/-- Every space with a point-countable basis is first countable. -/
theorem HasPointCountableBasis.firstCountableTopology {X : Type*} [TopologicalSpace X]
    (h : HasPointCountableBasis X) : FirstCountableTopology X := by
  obtain ⟨ℬ, hℬ, hℬ_cnt⟩ := hasPointCountableBasis_iff.mp h
  refine ⟨fun x ↦ ⟨{U ∈ ℬ | x ∈ U}, hℬ_cnt x, le_antisymm ?_ ?_⟩⟩
  · exact Filter.le_generate_iff.mpr fun U hU ↦ (hℬ.isOpen hU.1).mem_nhds hU.2
  · intro V hV
    obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.mp hV
    obtain ⟨U, hUℬ, hxU, hUW⟩ := hℬ.exists_subset_of_mem_open hxW hWo
    exact Filter.mem_of_superset (Filter.mem_generate_of_mem ⟨hUℬ, hxU⟩) (hUW.trans hWV)

/-- Every second-countable topological space has a point-countable basis. -/
theorem SecondCountableTopology.hasPointCountableBasis (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] : HasPointCountableBasis X :=
  hasPointCountableBasis_iff.mpr
    ⟨countableBasis X, isBasis_countableBasis X,
      fun _ ↦ (countable_countableBasis X).mono fun _ h ↦ h.1⟩

private lemma forall_countable_mem_of_isSigmaLocallyFiniteCollection {X : Type*}
    [TopologicalSpace X] {ℬ : Set (Set X)} (hℬ : IsSigmaLocallyFiniteCollection ℬ) :
    ∀ x : X, {U ∈ ℬ | x ∈ U}.Countable := by
  obtain ⟨F, hFcov, hF⟩ := isSigmaLocallyFiniteCollection_iff.mp hℬ
  intro x
  have hsub : {U ∈ ℬ | x ∈ U} ⊆ ⋃ n : ℕ, Subtype.val '' {U : F n | x ∈ (U : Set X)} := by
    intro U ⟨hUℬ, hxU⟩
    rw [← hFcov] at hUℬ
    obtain ⟨n, hn⟩ := mem_iUnion.mp hUℬ
    exact mem_iUnion.mpr ⟨n, ⟨U, hn⟩, hxU, rfl⟩
  refine (countable_iUnion fun n ↦ ?_).mono hsub
  exact ((hF n).2.point_finite x).countable.image Subtype.val

/-- Every pseudometric space has a point-countable basis. -/
theorem PseudoMetricSpace.hasPointCountableBasis (X : Type*) [PseudoMetricSpace X] :
    HasPointCountableBasis X := by
  obtain ⟨ℬ, hℬ, hℬ_slf⟩ := Metric.exists_isTopologicalBasis_isSigmaLocallyFiniteCollection X
  exact hasPointCountableBasis_iff.mpr
    ⟨ℬ, hℬ, forall_countable_mem_of_isSigmaLocallyFiniteCollection hℬ_slf⟩

/-- Every metric space has a point-countable basis. -/
theorem MetricSpace.hasPointCountableBasis (X : Type*) [MetricSpace X] :
    HasPointCountableBasis X :=
  PseudoMetricSpace.hasPointCountableBasis X

/-- Every pseudometrizable topological space has a point-countable basis. -/
theorem PseudoMetrizableSpace.hasPointCountableBasis (X : Type*) [TopologicalSpace X]
    [PseudoMetrizableSpace X] : HasPointCountableBasis X := by
  obtain ⟨ℬ, hℬ, hℬ_slf⟩ := exists_isTopologicalBasis_isSigmaLocallyFiniteCollection X
  exact hasPointCountableBasis_iff.mpr
    ⟨ℬ, hℬ, forall_countable_mem_of_isSigmaLocallyFiniteCollection hℬ_slf⟩

/-- Every metrizable topological space has a point-countable basis. -/
theorem MetrizableSpace.hasPointCountableBasis (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] : HasPointCountableBasis X :=
  PseudoMetrizableSpace.hasPointCountableBasis X

end PointCountableBasis

/-! ### Left-separated topological spaces -/

section LeftSeparated

/-- A topological space $X$ is *left-separated* if there exists a well-ordering $r$ of $X$ such
that every strict initial segment $\{y \in X \mid r\,y\,x\}$ is closed in $X$. -/
def IsLeftSeparated (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ r : X → X → Prop, IsWellOrder X r ∧ ∀ x : X, IsClosed {y : X | r y x}

/-- Definitional unfolding of `IsLeftSeparated`. -/
lemma isLeftSeparated_def (X : Type*) [TopologicalSpace X] :
    IsLeftSeparated X =
      (∃ r : X → X → Prop, IsWellOrder X r ∧ ∀ x : X, IsClosed {y : X | r y x}) := by
  rfl

/-- Unfolding characterization of `IsLeftSeparated`. -/
@[simp]
lemma isLeftSeparated_iff {X : Type*} [TopologicalSpace X] :
    IsLeftSeparated X ↔
      ∃ r : X → X → Prop, IsWellOrder X r ∧ ∀ x : X, IsClosed {y : X | r y x} := by
  exact Iff.rfl

/-- Left-separation is hereditary to arbitrary subspaces. -/
theorem IsLeftSeparated.subtype {X : Type*} [TopologicalSpace X]
    (h : IsLeftSeparated X) (S : Set X) : IsLeftSeparated S := by
  obtain ⟨r, hr, hclosed⟩ := isLeftSeparated_iff.mp h
  let _ : IsWellOrder X r := hr
  let rS : S → S → Prop := r.onFun Subtype.val
  have hrS : IsWellOrder S rS := Subtype.val_injective.isWellOrder r
  refine isLeftSeparated_iff.mpr ⟨rS, hrS, fun x ↦ ?_⟩
  have heq : {y : S | rS y x} = Subtype.val ⁻¹' {y : X | r y x.1} := rfl
  rw [heq]
  exact (hclosed x.1).preimage continuous_subtype_val

/-- Every countable $T_1$ space is left-separated. -/
theorem IsLeftSeparated.of_countable (X : Type*) [TopologicalSpace X]
    [T1Space X] [Countable X] : IsLeftSeparated X := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat X
  let r : X → X → Prop := (· < · : ℕ → ℕ → Prop).onFun f
  have hr : IsWellOrder X r := hf.isWellOrder (· < ·)
  refine isLeftSeparated_iff.mpr ⟨r, hr, fun x ↦ ?_⟩
  have hfin : {y : X | r y x}.Finite :=
    (Set.finite_Iio (f x)).preimage hf.injOn
  exact hfin.isClosed

/-- Every space satisfying `TopologicalSpace.IsLeftSeparatedSpace` (which uses an initial ordinal
enumeration $\kappa.\mathrm{ord}$) is left-separated in the sense of `IsLeftSeparated`. -/
theorem isLeftSeparated_of_isLeftSeparatedSpace {X : Type*} [TopologicalSpace X]
    (h : IsLeftSeparatedSpace X) : IsLeftSeparated X := by
  obtain ⟨_, _, e, hclosed⟩ := h
  let r : X → X → Prop := (· < ·).onFun e.symm
  have hr : IsWellOrder X r := e.symm.injective.isWellOrder (· < ·)
  refine isLeftSeparated_iff.mpr ⟨r, hr, fun x ↦ ?_⟩
  have heq : {y : X | r y x} = e '' Set.Iio (e.symm x) := by
    ext y
    simp only [mem_ofPred_eq, mem_image, mem_Iio, r, Function.onFun]
    exact ⟨fun hlt ↦ ⟨e.symm y, hlt, e.apply_symm_apply y⟩,
      fun ⟨a, ha, hay⟩ ↦ by subst hay; simpa using ha⟩
  rw [heq]
  exact hclosed (e.symm x)

/-- On countably infinite $T_1$ spaces, `IsLeftSeparated` and `IsLeftSeparatedSpace` are
equivalent (both hold). Note that on general infinite spaces without `T1Space` or a
point-countable basis, `IsLeftSeparated` is strictly weaker than `IsLeftSeparatedSpace`. -/
theorem isLeftSeparated_iff_isLeftSeparatedSpace_of_countable (X : Type*) [TopologicalSpace X]
    [T1Space X] [Infinite X] [Countable X] :
    IsLeftSeparated X ↔ IsLeftSeparatedSpace X :=
  ⟨fun _ ↦ IsLeftSeparatedSpace.of_countable_infinite X,
    fun h ↦ isLeftSeparated_of_isLeftSeparatedSpace h⟩

/-- Every second-countable left-separated space is countable. -/
theorem IsLeftSeparated.countable_of_secondCountable (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] (h : IsLeftSeparated X) : Countable X := by
  obtain ⟨r, hr, hclosed⟩ := isLeftSeparated_iff.mp h
  let _ : IsWellOrder X r := hr
  let ℬ := countableBasis X
  have hℬ : IsTopologicalBasis ℬ := isBasis_countableBasis X
  have hmem : ∀ x : X, x ∈ {y : X | ¬ r y x} := fun x ↦ irrefl_of r x
  choose B hBℬ hxB hBsub using fun x : X ↦
    hℬ.exists_subset_of_mem_open (hmem x) (hclosed x).isOpen_compl
  have : Countable ℬ := (countable_countableBasis X).to_subtype
  refine Function.Injective.countable (f := fun x : X ↦ (⟨B x, hBℬ x⟩ : ℬ)) fun x y heq ↦ ?_
  have hBeq : B x = B y := congrArg Subtype.val heq
  have h1 : ¬ r x y := hBsub y (hBeq ▸ hxB x)
  have h2 : ¬ r y x := hBsub x (hBeq.symm ▸ hxB y)
  exact trichotomous_of r x y |>.elim (fun hxy ↦ (h1 hxy).elim)
    (fun h' ↦ h'.elim id fun hyx ↦ (h2 hyx).elim)

/-- No uncountable subset of $\mathbb{R}$ is left-separated. -/
theorem not_isLeftSeparated_uncountable_real_subset {X : Set ℝ}
    (hX : ¬ X.Countable) : ¬ IsLeftSeparated X := fun hsep ↦
  hX (countable_coe_iff.mp (hsep.countable_of_secondCountable X))

end LeftSeparated

/-! ### Fleissner's theorem on $T_1$ spaces with a point-countable basis -/

section FleissnerTopological

universe u

/-- Failure of stationarity of $\{M \in [X]^{\le\omega} \mid \overline{M} \setminus M \neq
\emptyset\}$ is hereditary to every subspace $S \subseteq X$ (via trace projection). -/
theorem not_isStationary_closure_sdiff_subtype {X : Type u} [TopologicalSpace X]
    (S : Set X)
    (hnot : ¬ Set.CountableSubset.IsStationary
      {M : Set.CountableSubset X | (closure (M : Set X) \ (M : Set X)).Nonempty}) :
    ¬ Set.CountableSubset.IsStationary
      {M : Set.CountableSubset S | (closure (M : Set S) \ (M : Set S)).Nonempty} := by
  intro hS
  have hpre : Set.CountableSubset.IsStationary
      (Set.CountableSubset.comap Subtype.val Subtype.val_injective ⁻¹'
        {M : Set.CountableSubset S | (closure (M : Set S) \ (M : Set S)).Nonempty}) :=
    (Set.CountableSubset.isStationary_preimage_comap_iff Subtype.val_injective).mpr hS
  refine hnot (hpre.mono fun M hM ↦ ?_)
  obtain ⟨⟨x, hxS⟩, hxcl, hxn⟩ := hM
  refine ⟨x, ?_, fun hxM ↦ hxn hxM⟩
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image] at hxcl
  have hsub : Subtype.val '' ((Set.CountableSubset.comap Subtype.val
      Subtype.val_injective M : Set.CountableSubset S) : Set S) ⊆ (M : Set X) := by
    rintro _ ⟨y, hy, hyx⟩
    exact hyx ▸ hy
  exact closure_mono hsub hxcl

private def IsHClosed {X : Type u} (h : List X → Set.CountableSubset X) (A : Set X) : Prop :=
  ∀ u : List X, (∀ x ∈ u, x ∈ A) → (h u : Set X) ⊆ A

private lemma isClosed_of_isHClosed {X : Type u} [TopologicalSpace X]
    (hpcb : HasPointCountableBasis X) {h : List X → Set.CountableSubset X}
    (hclosed : ∀ M : Set.CountableSubset X,
      M ∈ Set.CountableSubset.skolemClosedSet h → IsClosed (M : Set X))
    {A : Set X} (hA : IsHClosed h A) : IsClosed A := by
  have : FirstCountableTopology X := hpcb.firstCountableTopology
  rw [← closure_subset_iff_isClosed]
  intro x hxcl
  obtain ⟨U, hU⟩ := exists_antitone_basis (𝓝 x)
  have hex : ∀ n : ℕ, ∃ y : X, y ∈ U n ∩ A := fun n ↦
    mem_closure_iff_nhds.mp hxcl (U n) (hU.mem n)
  choose a haU haA using hex
  let D : Set.CountableSubset X := ⟨Set.range a, Set.countable_range a⟩
  have hxD : x ∈ closure (D : Set X) := by
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨n, -, hnV⟩ := hU.toHasBasis.mem_iff.mp hV
    exact ⟨a n, hnV (haU n), mem_range_self n⟩
  let M : Set.CountableSubset X := Set.CountableSubset.skolemClosure h D
  have hMclosed : IsClosed (M : Set X) :=
    hclosed M (Set.CountableSubset.skolemClosure_mem_skolemClosedSet h D)
  have hMsub : (M : Set X) ⊆ A := by
    have hstep : ∀ n : ℕ, ((Set.CountableSubset.skolemStep h)^[n] D : Set X) ⊆ A := by
      intro n
      induction n with
      | zero =>
        rintro _ ⟨k, rfl⟩
        exact haA k
      | succ n ih =>
        intro y hy
        rw [Function.iterate_succ_apply'] at hy
        change y ∈ Set.CountableSubset.skolemStep h ((Set.CountableSubset.skolemStep h)^[n] D) at hy
        rw [Set.CountableSubset.mem_skolemStep_iff] at hy
        rcases hy with hyb | ⟨u, hu, hyu⟩
        · exact ih hyb
        · exact hA u (fun z hz ↦ ih (hu z hz)) hyu
    intro y hy
    obtain ⟨n, hn⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hy
    exact hstep n hn
  have hDM : (D : Set X) ⊆ (M : Set X) := Set.CountableSubset.le_skolemClosure h D
  exact hMsub (hMclosed.closure_eq ▸ closure_mono hDM hxD)

private def skolemClosureGen {X : Type u}
    (h : List X → Set.CountableSubset X) (S : Set X) : Set X :=
  ⋃ (u : List X) (_ : ∀ x ∈ u, x ∈ S),
    (Set.CountableSubset.skolemClosure h (Set.CountableSubset.ofList u) : Set X)

private lemma subset_skolemClosureGen {X : Type u}
    (h : List X → Set.CountableSubset X) (S : Set X) : S ⊆ skolemClosureGen h S := by
  intro x hxS
  refine mem_iUnion₂.mpr ⟨[x], fun y hy ↦ by simp only [List.mem_singleton] at hy; exact hy ▸ hxS,
    Set.CountableSubset.le_skolemClosure h (Set.CountableSubset.ofList [x]) (by simp)⟩

private lemma skolemClosureGen_mono {X : Type u}
    (h : List X → Set.CountableSubset X) {S T : Set X} (hST : S ⊆ T) :
    skolemClosureGen h S ⊆ skolemClosureGen h T := by
  intro x hx
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨u, fun y hy ↦ hST (hu y hy), hxu⟩

private lemma isHClosed_skolemClosureGen {X : Type u}
    (h : List X → Set.CountableSubset X) (S : Set X) : IsHClosed h (skolemClosureGen h S) := by
  intro v hv
  have hex : ∃ u : List X, (∀ z ∈ u, z ∈ S) ∧
      ∀ y ∈ v, y ∈ Set.CountableSubset.skolemClosure h (Set.CountableSubset.ofList u) := by
    induction v with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons y vs ih =>
      obtain ⟨u₁, hu₁, hyu₁⟩ := mem_iUnion₂.mp (hv y List.mem_cons_self)
      obtain ⟨u₂, hu₂, hvs⟩ := ih fun z hz ↦ hv z (List.mem_cons_of_mem y hz)
      refine ⟨u₁ ++ u₂, fun z hz ↦ (List.mem_append.mp hz).elim (hu₁ z) (hu₂ z), fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzvs
      · exact Set.CountableSubset.skolemClosure_mono h
          (fun _ hmem ↦ Set.CountableSubset.mem_ofList_iff.mpr
            (List.mem_append_left u₂ (Set.CountableSubset.mem_ofList_iff.mp hmem))) hyu₁
      · exact Set.CountableSubset.skolemClosure_mono h
          (fun _ hmem ↦ Set.CountableSubset.mem_ofList_iff.mpr
            (List.mem_append_right u₁ (Set.CountableSubset.mem_ofList_iff.mp hmem))) (hvs z hzvs)
  obtain ⟨u, hu, hvu⟩ := hex
  intro z hz
  refine mem_iUnion₂.mpr ⟨u, hu, ?_⟩
  exact Set.CountableSubset.skolemClosure_mem_skolemClosedSet h
    (Set.CountableSubset.ofList u) v hvu hz

private lemma lift_list_mem {X : Type u} {S : Set X} :
    ∀ u : List X, (∀ x ∈ u, x ∈ S) → ∃ v : List S, v.map Subtype.val = u
  | [], _ => ⟨[], rfl⟩
  | x :: xs, hu => by
    obtain ⟨v, hv⟩ := lift_list_mem xs fun y hy ↦ hu y (List.mem_cons_of_mem x hy)
    exact ⟨⟨x, hu x List.mem_cons_self⟩ :: v, congrArg (x :: ·) hv⟩

private lemma card_list_le_max {α : Type u} : #(List α) ≤ max #α Cardinal.aleph0 := by
  let ψ : (Σ n : ℕ, Fin n → α) → List α := fun ⟨_, f⟩ ↦ List.ofFn f
  have hsurj : Surjective ψ := fun l ↦ ⟨⟨l.length, l.get⟩, List.ofFn_get l⟩
  have hfin : ∀ n : ℕ, #(Fin n → α) ≤ max #α Cardinal.aleph0 := fun n ↦ by
    induction n with
    | zero =>
      let e0 : (Fin 0 → α) ≃ PUnit.{u + 1} :=
        ⟨fun _ ↦ PUnit.unit, fun _ i ↦ Fin.elim0 i,
          fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ rfl⟩
      rw [Cardinal.mk_congr e0, Cardinal.mk_punit]
      exact Cardinal.one_lt_aleph0.le.trans (le_max_right _ _)
    | succ n ih =>
      let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
        { toFun := fun f ↦ (f 0, Fin.tail f)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun f ↦ Fin.cons_self_tail f
          right_inv := fun ⟨a, f⟩ ↦ Prod.ext (by simp) (by ext i; simp) }
      rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      have hmul : #α * #(Fin n → α) ≤ max #α Cardinal.aleph0 * max #α Cardinal.aleph0 :=
        mul_le_mul' (le_max_left _ _) ih
      have hself : max #α Cardinal.aleph0 * max #α Cardinal.aleph0 = max #α Cardinal.aleph0 :=
        Cardinal.mul_eq_self (le_max_right _ _)
      exact hmul.trans_eq hself
  have hsum : #(Σ n : ℕ, Fin n → α) ≤ max #α Cardinal.aleph0 := by
    rw [Cardinal.mk_sigma]
    have h1 : Cardinal.sum (fun n : ℕ ↦ #(Fin n → α)) ≤
        Cardinal.sum (fun _ : ℕ ↦ max #α Cardinal.aleph0) :=
      Cardinal.sum_le_sum _ _ fun n ↦ hfin n
    have h2 : Cardinal.sum (fun _ : ℕ ↦ max #α Cardinal.aleph0) =
        Cardinal.aleph0 * max #α Cardinal.aleph0 := by
      simp [Cardinal.sum_const]
    have h3 : Cardinal.aleph0 * max #α Cardinal.aleph0 = max #α Cardinal.aleph0 :=
      (Cardinal.mul_eq_max (le_refl _) (le_max_right _ _)).trans
        (max_eq_right (le_max_right _ _))
    exact h1.trans (h2 ▸ h3.le)
  exact (Cardinal.mk_le_of_surjective hsurj).trans hsum

private lemma card_skolemClosureGen_le {X : Type u}
    (h : List X → Set.CountableSubset X) (S : Set X) :
    #(skolemClosureGen h S) ≤ max #S Cardinal.aleph0 := by
  let ψ : (Σ u : List S,
      ↥(Set.CountableSubset.skolemClosure h (Set.CountableSubset.ofList (u.map Subtype.val)) :
        Set X)) → ↥(skolemClosureGen h S) :=
    fun ⟨u, x, hx⟩ ↦ ⟨x, mem_iUnion₂.mpr ⟨u.map Subtype.val, fun z hz ↦ by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz; exact y.2, hx⟩⟩
  have hsurj : Surjective ψ := by
    rintro ⟨x, hx⟩
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    obtain ⟨v, hv⟩ := lift_list_mem u hu
    exact ⟨⟨v, x, hv.symm ▸ hxu⟩, rfl⟩
  have hle := Cardinal.mk_le_of_surjective hsurj
  rw [Cardinal.mk_sigma] at hle
  have h1 : Cardinal.sum (fun u : List S ↦
      #(Set.CountableSubset.skolemClosure h (Set.CountableSubset.ofList (u.map Subtype.val)) :
        Set X)) ≤ Cardinal.sum (fun _ : List S ↦ Cardinal.aleph0) := by
    refine Cardinal.sum_le_sum _ _ fun u ↦ ?_
    exact Cardinal.le_aleph0_iff_set_countable.mpr (Set.CountableSubset.countable_coe _)
  have h2 : Cardinal.sum (fun _ : List S ↦ Cardinal.aleph0) = #(List S) * Cardinal.aleph0 := by
    simp [Cardinal.sum_const]
  have h3 : #(List S) * Cardinal.aleph0 ≤ max #S Cardinal.aleph0 * Cardinal.aleph0 :=
    mul_le_mul' card_list_le_max le_rfl
  have h4 : max #S Cardinal.aleph0 * Cardinal.aleph0 = max #S Cardinal.aleph0 :=
    (Cardinal.mul_eq_max (le_max_right _ _) le_rfl).trans (max_eq_left (le_max_right _ _))
  exact hle.trans (h1.trans (h2 ▸ h3.trans_eq h4))

private lemma exists_gt_in_ord_toType {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (β : κ.ord.ToType) : ∃ γ : κ.ord.ToType, β < γ := by
  by_contra! hle
  have hsub : (Set.univ : Set κ.ord.ToType) = (insert β (Set.Iio β) : Set κ.ord.ToType) := by
    ext γ
    simp only [mem_univ, mem_insert_iff, mem_Iio, true_iff]
    exact (lt_or_eq_of_le (hle γ)).symm
  have hlt : #(Set.Iio β) < κ := by
    have h1 := Cardinal.mk_Iio_lt β (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rwa [Cardinal.mk_ord_toType] at h1
  have hcard : #κ.ord.ToType = #((insert β (Set.Iio β) : Set κ.ord.ToType)) := by
    rw [← hsub, Cardinal.mk_univ]
  have hle_ins : #((insert β (Set.Iio β) : Set κ.ord.ToType)) ≤ #(Set.Iio β) + 1 :=
    Cardinal.mk_insert_le
  have hsum_lt : #(Set.Iio β) + 1 < κ := by
    by_cases hfin : #(Set.Iio β) < Cardinal.aleph0
    · exact (Cardinal.add_lt_aleph0 hfin Cardinal.one_lt_aleph0).trans_le hκ
    · push Not at hfin
      rwa [Cardinal.add_eq_max hfin, max_eq_left (Cardinal.one_lt_aleph0.le.trans hfin)]
  rw [Cardinal.mk_ord_toType] at hcard
  exact (hcard.trans_le hle_ins).not_gt hsum_lt

private lemma isWellOrdered_le_card_aux {X : Type u} [TopologicalSpace X] [T1Space X]
    (hpcb : HasPointCountableBasis X) {h : List X → Set.CountableSubset X}
    (hclosed : ∀ M : Set.CountableSubset X,
      M ∈ Set.CountableSubset.skolemClosedSet h → IsClosed (M : Set X)) :
    ∀ κ : Cardinal.{u}, ∀ Y : Set X, #Y = κ →
      ∃ r : Y → Y → Prop, IsWellOrder Y r ∧
        (∀ y : Y, IsClosed {z : Y | r z y}) ∧
        (Cardinal.aleph0 ≤ #Y → ∀ y : Y, #{z : Y | r z y} < #Y) := by
  intro κ
  induction κ using Cardinal.lt_wf.induction with
  | ind κ ih =>
    intro Y hYcard
    by_cases hcnt : κ ≤ Cardinal.aleph0
    · have : Countable Y := Cardinal.mk_le_aleph0_iff.mp (hYcard ▸ hcnt)
      obtain ⟨f, hf⟩ := Countable.exists_injective_nat Y
      let r : Y → Y → Prop := (· < · : ℕ → ℕ → Prop).onFun f
      have hr : IsWellOrder Y r := hf.isWellOrder (· < ·)
      refine ⟨r, hr, fun y ↦ ?_, fun hinf y ↦ ?_⟩
      · exact ((Set.finite_Iio (f y)).preimage hf.injOn).isClosed
      · have hfin : {z : Y | r z y}.Finite := (Set.finite_Iio (f y)).preimage hf.injOn
        exact (Cardinal.lt_aleph0_iff_set_finite.mpr hfin).trans_le hinf
    · push Not at hcnt
      have hκ_ge : Cardinal.aleph0 ≤ κ := hcnt.le
      have hcard_eq : #κ.ord.ToType = #Y := (Cardinal.mk_ord_toType κ).trans hYcard.symm
      obtain ⟨e⟩ := Cardinal.eq.mp hcard_eq
      let eX : κ.ord.ToType → X := fun α ↦ (e α).1
      let B : κ.ord.ToType → Set X :=
        fun α ↦ Y ∩ skolemClosureGen h (eX '' Set.Iio α)
      have hB_sub : ∀ α, B α ⊆ Y := fun _ ↦ inter_subset_left
      have hB_closed : ∀ α, IsClosed (Subtype.val ⁻¹' B α : Set Y) := fun α ↦ by
        have heq : (Subtype.val ⁻¹' B α : Set Y) =
            Subtype.val ⁻¹' skolemClosureGen h (eX '' Set.Iio α) := by
          ext y
          exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨y.2, hy⟩⟩
        rw [heq]
        exact (isClosed_of_isHClosed hpcb hclosed
          (isHClosed_skolemClosureGen h _)).preimage continuous_subtype_val
      have hB_mono : Monotone B := fun α β hαβ ↦
        inter_subset_inter_right Y (skolemClosureGen_mono h (image_mono (Set.Iio_subset_Iio hαβ)))
      have hB_card : ∀ α, #(B α) < κ := fun α ↦ by
        have h1 : #(B α) ≤ #(skolemClosureGen h (eX '' Set.Iio α)) :=
          Cardinal.mk_le_mk_of_subset inter_subset_right
        have h2 : #(skolemClosureGen h (eX '' Set.Iio α)) ≤
            max #(eX '' Set.Iio α) Cardinal.aleph0 :=
          card_skolemClosureGen_le h (eX '' Set.Iio α)
        have h3 : #(eX '' Set.Iio α) ≤ #(Set.Iio α) := Cardinal.mk_image_le
        have h4 : #(Set.Iio α) < κ := by
          have hlt := Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
          rwa [Cardinal.mk_ord_toType] at hlt
        exact (h1.trans h2).trans_lt (max_lt (h3.trans_lt h4) hcnt)
      have hB_cov : ∀ y : Y, ({α : κ.ord.ToType | y.1 ∈ B α}).Nonempty := fun y ↦ by
        obtain ⟨α, hα⟩ := exists_gt_in_ord_toType hκ_ge (e.symm y)
        refine ⟨α, y.2, subset_skolemClosureGen h _ ⟨e.symm y, hα, ?_⟩⟩
        simp [eX]
      let layer : Y → κ.ord.ToType := fun y ↦
        wellFounded_lt.min {α | y.1 ∈ B α} (hB_cov y)
      have hy_B_layer : ∀ y : Y, y.1 ∈ B (layer y) := fun y ↦
        wellFounded_lt.min_mem {α | y.1 ∈ B α} (hB_cov y)
      have hy_not_lt_layer : ∀ {y : Y} {β : κ.ord.ToType}, β < layer y → y.1 ∉ B β :=
        fun {y} {β} hlt hyB ↦ wellFounded_lt.not_lt_min {α | y.1 ∈ B α} hyB hlt
      have hlayer_not_lim : ∀ y : Y,
          ¬ ((∃ β, β < layer y) ∧ ∀ β < layer y, ∃ γ < layer y, β < γ) := by
        intro y ⟨hne, hlim⟩
        have hmem := hy_B_layer y
        have hlim_eq : skolemClosureGen h (eX '' Set.Iio (layer y)) =
            ⋃ (β : κ.ord.ToType) (_ : β < layer y), skolemClosureGen h (eX '' Set.Iio β) := by
          refine Subset.antisymm (fun x hx ↦ ?_) ?_
          · obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
            have hex : ∃ β < layer y, ∀ z ∈ u, z ∈ eX '' Set.Iio β := by
              clear hxu
              induction u with
              | nil =>
                obtain ⟨β, hβ⟩ := hne
                exact ⟨β, hβ, fun _ hm ↦ by simp at hm⟩
              | cons z zs ihu =>
                obtain ⟨δ, hδ, hδz⟩ := hu z List.mem_cons_self
                obtain ⟨γ₁, hγ₁, hδγ₁⟩ := hlim δ hδ
                obtain ⟨γ₂, hγ₂, hzs⟩ := ihu fun w hw ↦ hu w (List.mem_cons_of_mem _ hw)
                refine ⟨max γ₁ γ₂, max_lt hγ₁ hγ₂, fun w hw ↦ ?_⟩
                rcases List.mem_cons.mp hw with rfl | hwzs
                · exact ⟨δ, mem_Iio.mpr (hδγ₁.trans_le (le_max_left _ _)), hδz⟩
                · obtain ⟨η, hη, hηw⟩ := hzs w hwzs
                  exact ⟨η, mem_Iio.mpr ((mem_Iio.mp hη).trans_le (le_max_right _ _)), hηw⟩
            obtain ⟨β, hβ, hβu⟩ := hex
            exact mem_iUnion₂.mpr ⟨β, hβ, mem_iUnion₂.mpr ⟨u, hβu, hxu⟩⟩
          · exact iUnion₂_subset fun β hβ ↦
              skolemClosureGen_mono h (image_mono (Set.Iio_subset_Iio hβ.le))
        have hmem' : y.1 ∈ ⋃ (β : κ.ord.ToType) (_ : β < layer y), B β := by
          have : y.1 ∈ skolemClosureGen h (eX '' Set.Iio (layer y)) := hmem.2
          rw [hlim_eq] at this
          obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp this
          exact mem_iUnion₂.mpr ⟨β, hβ, y.2, hxβ⟩
        obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hmem'
        exact hy_not_lt_layer hβ hyβ
      let D : κ.ord.ToType → Set X := fun γ ↦ B γ \ ⋃ (β : κ.ord.ToType) (_ : β < γ), B β
      have hD_sub_B : ∀ γ, D γ ⊆ B γ := fun _ ↦ sdiff_subset
      have hy_D_layer : ∀ y : Y, y.1 ∈ D (layer y) := fun y ↦
        ⟨hy_B_layer y, fun hmem ↦ let ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hmem; hy_not_lt_layer hβ hyβ⟩
      have hD_ih : ∀ γ : κ.ord.ToType, ∃ rγ : D γ → D γ → Prop,
          IsWellOrder (D γ) rγ ∧ ∀ w : D γ, IsClosed {z : D γ | rγ z w} := by
        intro γ
        have hlt_κ : #(D γ) < κ := (Cardinal.mk_le_mk_of_subset (hD_sub_B γ)).trans_lt (hB_card γ)
        obtain ⟨rγ, hrγ, hclγ, _⟩ := ih #(D γ) hlt_κ (D γ) rfl
        exact ⟨rγ, hrγ, hclγ⟩
      choose rD hrD hclD using hD_ih
      have hrD_cast : ∀ {γ₁ γ₂ : κ.ord.ToType}, γ₁ = γ₂ →
          ∀ {a : D γ₁} {b : D γ₂} {a' : D γ₂} {b' : D γ₁},
          a'.1 = a.1 → b'.1 = b.1 → rD γ₁ a b' → rD γ₂ a' b := by
        rintro γ₁ _ rfl a b a' b' ha hb hrab
        obtain rfl : a' = a := Subtype.ext ha
        obtain rfl : b' = b := Subtype.ext hb
        exact hrab
      let r : Y → Y → Prop := fun y z ↦
        layer y < layer z ∨
          ∃ heq : layer y = layer z,
            rD (layer z) ⟨y.1, heq ▸ hy_D_layer y⟩ ⟨z.1, hy_D_layer z⟩
      have hr : IsWellOrder Y r :=
        { trichotomous := fun y z hnyz hnzy ↦ by
            have hle1 : layer z ≤ layer y := le_of_not_gt fun hlt ↦ hnyz (Or.inl hlt)
            have hle2 : layer y ≤ layer z := le_of_not_gt fun hlt ↦ hnzy (Or.inl hlt)
            have heq : layer y = layer z := le_antisymm hle2 hle1
            let _ := hrD (layer z)
            have h1 : ¬ rD (layer z) ⟨y.1, heq ▸ hy_D_layer y⟩ ⟨z.1, hy_D_layer z⟩ :=
              fun h ↦ hnyz (Or.inr ⟨heq, h⟩)
            have h2 : ¬ rD (layer z) ⟨z.1, hy_D_layer z⟩ ⟨y.1, heq ▸ hy_D_layer y⟩ := fun h ↦
              hnzy (Or.inr ⟨heq.symm, hrD_cast heq.symm rfl rfl h⟩)
            have hsub_eq := trichotomous_of (rD (layer z))
              ⟨y.1, heq ▸ hy_D_layer y⟩ ⟨z.1, hy_D_layer z⟩ |>.resolve_left h1 |>.resolve_right h2
            exact Subtype.ext (congrArg (Subtype.val : D (layer z) → X) hsub_eq)
          wf := by
            refine ⟨fun y ↦ ?_⟩
            have hacc : ∀ (γ : κ.ord.ToType) (w : D γ) (y : Y),
                layer y = γ → y.1 = w.1 → Acc r y := by
              intro γ
              refine wellFounded_lt.induction
                (C := fun γ ↦ ∀ (w : D γ) (y : Y), layer y = γ → y.1 = w.1 → Acc r y)
                γ fun γ ihγ ↦ ?_
              intro w
              refine (hrD γ).wf.induction
                (C := fun w ↦ ∀ (y : Y), layer y = γ → y.1 = w.1 → Acc r y)
                w fun w ihw y hyγ hyw ↦ ?_
              refine Acc.intro y fun z hzy ↦ ?_
              rcases hzy with hlt | ⟨heq, hrzy⟩
              · exact ihγ (layer z) (hyγ ▸ hlt) ⟨z.1, hy_D_layer z⟩ z rfl rfl
              · have heq' : layer z = γ := heq.trans hyγ
                have hzw : rD γ ⟨z.1, heq' ▸ hy_D_layer z⟩ w :=
                  hrD_cast hyγ rfl hyw hrzy
                exact ihw ⟨z.1, heq' ▸ hy_D_layer z⟩ hzw z heq' rfl
            exact hacc (layer y) ⟨y.1, hy_D_layer y⟩ y rfl rfl }
      refine ⟨r, hr, fun y ↦ ?_, fun _ y ↦ ?_⟩
      · let γ := layer y
        have hprev_closed : IsClosed (Subtype.val ⁻¹' ⋃ (β : κ.ord.ToType) (_ : β < γ), B β :
            Set Y) := by
          have hnot_lim := hlayer_not_lim y
          by_cases hne : ∃ β, β < γ
          · have hmax : ∃ β < γ, ∀ δ < γ, δ ≤ β := by
              by_contra hno
              push Not at hno
              exact hnot_lim ⟨hne, hno⟩
            obtain ⟨β, hβγ, hmaxβ⟩ := hmax
            have heq : (⋃ (δ : κ.ord.ToType) (_ : δ < γ), B δ) = B β := by
              refine Subset.antisymm (iUnion₂_subset fun δ hδ ↦ hB_mono (hmaxβ δ hδ)) ?_
              exact subset_iUnion₂_of_subset β hβγ Subset.rfl
            rw [heq]
            exact hB_closed β
          · push Not at hne
            have heq : (⋃ (δ : κ.ord.ToType) (_ : δ < γ), B δ) = ∅ := by
              ext z
              simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
              intro δ hδ
              exact ((hne δ).not_gt hδ).elim
            rw [heq, preimage_empty]
            exact isClosed_empty
        have hsub_closed : IsClosed {w : D γ | rD γ w ⟨y.1, hy_D_layer y⟩} :=
          hclD γ ⟨y.1, hy_D_layer y⟩
        obtain ⟨F, hFclosed, hFeq⟩ := isClosed_induced_iff.mp hsub_closed
        have hset_eq : {z : Y | r z y} =
            (Subtype.val ⁻¹' ⋃ (β : κ.ord.ToType) (_ : β < γ), B β : Set Y) ∪
              ((Subtype.val ⁻¹' B γ : Set Y) ∩ (Subtype.val ⁻¹' F : Set Y)) := by
          ext z
          simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, r]
          constructor
          · rintro (hlt | ⟨heq, hrzy⟩)
            · exact Or.inl (mem_iUnion₂.mpr ⟨layer z, hlt, hy_B_layer z⟩)
            · have heqγ : layer z = γ := heq
              refine Or.inr ⟨heqγ ▸ hy_B_layer z, ?_⟩
              have hz_sub : (⟨z.1, heqγ ▸ hy_D_layer z⟩ : D γ) ∈
                  {w : D γ | rD γ w ⟨y.1, hy_D_layer y⟩} := hrzy
              rw [← hFeq] at hz_sub
              exact hz_sub
          · rintro (hprev | ⟨hzB, hzF⟩)
            · obtain ⟨β, hβγ, hzβ⟩ := mem_iUnion₂.mp hprev
              have hle : layer z ≤ β :=
                le_of_not_gt fun hgt ↦ hy_not_lt_layer hgt hzβ
              exact Or.inl (lt_of_le_of_lt hle hβγ)
            · by_cases hprev : z.1 ∈ ⋃ (β : κ.ord.ToType) (_ : β < γ), B β
              · obtain ⟨β, hβγ, hzβ⟩ := mem_iUnion₂.mp hprev
                have hle : layer z ≤ β :=
                  le_of_not_gt fun hgt ↦ hy_not_lt_layer hgt hzβ
                exact Or.inl (lt_of_le_of_lt hle hβγ)
              · have hlay_eq : layer z = γ := by
                  refine le_antisymm ?_ ?_
                  · exact le_of_not_gt fun hgt ↦ hy_not_lt_layer hgt hzB
                  · exact le_of_not_gt fun hlt ↦
                      hprev (mem_iUnion₂.mpr ⟨layer z, hlt, hy_B_layer z⟩)
                refine Or.inr ⟨hlay_eq, ?_⟩
                have hz_in : (⟨z.1, hlay_eq ▸ hy_D_layer z⟩ : D γ) ∈
                    (Subtype.val ⁻¹' F : Set (D γ)) := hzF
                rw [hFeq] at hz_in
                exact hz_in
        rw [hset_eq]
        exact hprev_closed.union ((hB_closed γ).inter (hFclosed.preimage continuous_subtype_val))
      · have hsub : {z : Y | r z y} ⊆ Subtype.val ⁻¹' B (layer y) := by
          intro z hz
          rcases hz with hlt | ⟨heq, _⟩
          · exact hB_mono hlt.le (hy_B_layer z)
          · exact heq ▸ hy_B_layer z
        have hinj : Injective (fun z : {z : Y | r z y} ↦ (⟨z.1.1, hsub z.2⟩ : B (layer y))) :=
          fun a b hab ↦
            Subtype.ext (Subtype.ext (congrArg (Subtype.val : B (layer y) → X) hab))
        exact (Cardinal.mk_le_of_injective hinj).trans_lt (hYcard.symm ▸ hB_card (layer y))

private lemma exists_wellOrder_card_lt_of_not_isStationary {X : Type u} [TopologicalSpace X]
    [T1Space X] (hpcb : HasPointCountableBasis X)
    (hnotstat : ¬ Set.CountableSubset.IsStationary
      {M : Set.CountableSubset X | (closure (M : Set X) \ (M : Set X)).Nonempty}) :
    ∃ r : X → X → Prop, IsWellOrder X r ∧ (∀ x : X, IsClosed {y : X | r y x}) ∧
      (Infinite X → ∀ x : X, #{y : X | r y x} < #X) := by
  rw [Set.CountableSubset.not_isStationary_iff] at hnotstat
  obtain ⟨𝒞, h𝒞_club, h𝒞_disj⟩ := hnotstat
  obtain ⟨hsk, hh_sub⟩ := Set.CountableSubset.exists_skolemClosedSet_subset_of_isClub h𝒞_club
  have hclosed : ∀ M : Set.CountableSubset X,
      M ∈ Set.CountableSubset.skolemClosedSet hsk → IsClosed (M : Set X) := by
    intro M hM
    rw [← closure_subset_iff_isClosed, ← sdiff_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    exact Set.disjoint_left.mp h𝒞_disj hne (hh_sub hM)
  obtain ⟨rU, hrU, hclU, hltU⟩ :=
    isWellOrdered_le_card_aux hpcb hclosed #(Set.univ : Set X) (Set.univ : Set X) rfl
  let _ : IsWellOrder (Set.univ : Set X) rU := hrU
  let eU : (Set.univ : Set X) ≃ₜ X := Homeomorph.Set.univ X
  let r : X → X → Prop := rU.onFun eU.symm
  have hr : IsWellOrder X r := eU.symm.injective.isWellOrder rU
  refine ⟨r, hr, fun x ↦ ?_, fun hinf x ↦ ?_⟩
  · have heq : {y : X | r y x} = eU '' {z : (Set.univ : Set X) | rU z (eU.symm x)} := by
      ext y
      simp only [mem_ofPred_eq, mem_image, r, Function.onFun]
      exact ⟨fun hlt ↦ ⟨eU.symm y, hlt, eU.apply_symm_apply y⟩,
        fun ⟨z, hz, hy⟩ ↦ by subst hy; simpa using hz⟩
    rw [heq]
    exact eU.isClosed_image.mpr (hclU (eU.symm x))
  · have hinfU : Cardinal.aleph0 ≤ #(Set.univ : Set X) := by
      rw [Cardinal.mk_univ]
      exact Cardinal.infinite_iff.mp hinf
    have hlt_x := hltU hinfU (eU.symm x)
    have heq_set : #({y : X | r y x}) = #({z : (Set.univ : Set X) | rU z (eU.symm x)}) := by
      refine Cardinal.mk_congr
        { toFun := fun ⟨y, hy⟩ ↦ ⟨eU.symm y, hy⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨eU z, by dsimp only [r, Function.onFun]; simpa using hz⟩
          left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (eU.apply_symm_apply y)
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (eU.symm_apply_apply z) }
    rw [heq_set]
    simpa [Cardinal.mk_univ] using hlt_x

/-- **Fleissner's topological characterization of left-separation**:
a $T_1$ space $X$ with a point-countable basis is not left-separated if and only if
$\{M \in [X]^{\le\omega} \mid \overline{M} \setminus M \neq \emptyset\}$ is stationary in
$[X]^{\le\omega}$. -/
theorem not_isLeftSeparated_iff_isStationary_closure_sdiff (X : Type u)
    [TopologicalSpace X] [T1Space X] (hpcb : HasPointCountableBasis X) :
    ¬ IsLeftSeparated X ↔
      Set.CountableSubset.IsStationary
        {M : Set.CountableSubset X | (closure (M : Set X) \ (M : Set X)).Nonempty} := by
  constructor
  · intro hnot
    by_contra hnotstat
    obtain ⟨r, hr, hcl, _⟩ := exists_wellOrder_card_lt_of_not_isStationary hpcb hnotstat
    exact hnot (isLeftSeparated_iff.mpr ⟨r, hr, hcl⟩)
  · classical
    intro hstat hsep
    obtain ⟨r, hr, hclosed⟩ := isLeftSeparated_iff.mp hsep
    let _ : IsWellOrder X r := hr
    obtain ⟨ℬ, hℬ, hℬ_cnt⟩ := hasPointCountableBasis_iff.mp hpcb
    let pickMin (y : X) (U : Set X) : X :=
      if hU : U.Nonempty then Classical.choose (hr.wf.has_min U hU) else y
    have hpick_mem : ∀ {y : X} {U : Set X}, U.Nonempty → pickMin y U ∈ U := by
      intro y U hU
      dsimp only [pickMin]
      split_ifs
      exact (Classical.choose_spec (hr.wf.has_min U hU)).1
    have hpick_min : ∀ {y : X} {U : Set X} (hU : U.Nonempty),
        ∀ z ∈ U, ¬ r z (pickMin y U) := by
      intro y U hU z hz
      dsimp only [pickMin]
      split_ifs
      exact (Classical.choose_spec (hr.wf.has_min U hU)).2 z hz
    let g : X → Set.CountableSubset X :=
      fun y ↦ ⟨pickMin y '' {U ∈ ℬ | y ∈ U}, (hℬ_cnt y).image _⟩
    obtain ⟨M, ⟨x, hxcl, hxnM⟩, hMclosed⟩ :=
      hstat _ (Set.CountableSubset.isClub_forall_mem g)
    have hx_open : IsOpen {z : X | ¬ r z x} := (hclosed x).isOpen_compl
    have hxx : x ∈ {z : X | ¬ r z x} := irrefl_of r x
    obtain ⟨U, hUℬ, hxU, hUsub⟩ := hℬ.exists_subset_of_mem_open hxx hx_open
    rw [mem_closure_iff] at hxcl
    obtain ⟨y, hyU, hyM⟩ := hxcl U (hℬ.isOpen hUℬ) hxU
    have hUne : U.Nonempty := ⟨x, hxU⟩
    let m := pickMin y U
    have hmM : m ∈ (M : Set X) :=
      hMclosed y hyM ⟨U, ⟨hUℬ, hyU⟩, rfl⟩
    have hmU : m ∈ U := hpick_mem hUne
    have hxm : ¬ r x m := hpick_min hUne x hxU
    have hmx : ¬ r m x := hUsub hmU
    have hx_eq_m : x = m := trichotomous_of r x m |>.resolve_left hxm |>.resolve_right hmx
    exact hxnM (hx_eq_m ▸ hmM)

/-- Any infinite left-separated $T_1$ space with a point-countable basis admits a left-separating
enumeration of initial-ordinal order type $(\#X).\mathrm{ord}$, hence satisfies
`TopologicalSpace.IsLeftSeparatedSpace`. -/
theorem IsLeftSeparated.isLeftSeparatedSpace_of_hasPointCountableBasis {X : Type u}
    [TopologicalSpace X] [T1Space X] [Infinite X] (hpcb : HasPointCountableBasis X)
    (h : IsLeftSeparated X) : IsLeftSeparatedSpace X := by
  have hnotstat : ¬ Set.CountableSubset.IsStationary
      {M : Set.CountableSubset X | (closure (M : Set X) \ (M : Set X)).Nonempty} :=
    (not_isLeftSeparated_iff_isStationary_closure_sdiff X hpcb).not.mp (not_not.mpr h)
  obtain ⟨r, hr, hcl, hlt_fn⟩ := exists_wellOrder_card_lt_of_not_isStationary hpcb hnotstat
  let _ : IsWellOrder X r := hr
  have hlt := hlt_fn inferInstance
  have htype_eq : Ordinal.type r = (#X).ord := by
    refine le_antisymm ?_ (Cardinal.ord_le.mpr (by rw [Ordinal.card_type]))
    by_contra! hgt
    let x : X := Ordinal.enum r ⟨(#X).ord, hgt⟩
    have hseg : (#X).ord = Ordinal.typein r x := (Ordinal.typein_enum r hgt).symm
    have hcard_seg : #({y : X | r y x}) = #X := by
      have hcard_ti : (Ordinal.typein r x).card = #({y : X | r y x}) := by
        rw [← Ordinal.type_subrel r x]
        exact Ordinal.card_type (Subrel r (r · x))
      rw [← hcard_ti, ← hseg, Cardinal.card_ord]
    exact (hlt x).ne hcard_seg
  obtain ⟨iso⟩ := Ordinal.type_eq.mp ((Ordinal.type_toType (#X).ord).trans htype_eq.symm)
  refine ⟨#X, Cardinal.infinite_iff.mp ‹Infinite X›, iso.toEquiv, fun b ↦ ?_⟩
  have heq : iso '' Set.Iio b = {y : X | r y (iso b)} := by
    ext y
    simp only [mem_image, mem_Iio, mem_ofPred_eq]
    constructor
    · rintro ⟨a, hab, rfl⟩
      exact iso.map_rel_iff.mpr hab
    · intro hy
      exact ⟨iso.symm y, iso.map_rel_iff.mp (by simpa using hy), iso.apply_symm_apply y⟩
  change IsClosed (iso '' Set.Iio b)
  rw [heq]
  exact hcl (iso b)

/-- Equivalence between `IsLeftSeparated` and `TopologicalSpace.IsLeftSeparatedSpace` for
infinite $T_1$ spaces with a point-countable basis. -/
theorem isLeftSeparated_iff_isLeftSeparatedSpace_of_hasPointCountableBasis {X : Type u}
    [TopologicalSpace X] [T1Space X] [Infinite X] (hpcb : HasPointCountableBasis X) :
    IsLeftSeparated X ↔ IsLeftSeparatedSpace X :=
  ⟨fun h ↦ h.isLeftSeparatedSpace_of_hasPointCountableBasis hpcb,
    fun h ↦ isLeftSeparated_of_isLeftSeparatedSpace h⟩

end FleissnerTopological

/-! ### Fleissner's metric characterization of left-separation -/

section FleissnerMetric

universe u

private lemma isClosed_of_pairwise_le_dist {X : Type*} [MetricSpace X] {S : Set X} {ε : ℝ}
    (hε : 0 < ε) (hS : S.Pairwise fun x y ↦ ε ≤ dist x y) : IsClosed S := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨x, hxS, hzx⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (half_pos hε)
  by_cases hzx_eq : z = x
  · exact hzx_eq ▸ hxS
  · have hpos : 0 < min (ε / 2) (dist z x) := lt_min (half_pos hε) (dist_pos.mpr hzx_eq)
    obtain ⟨y, hyS, hzy⟩ := Metric.mem_closure_iff.mp hz (min (ε / 2) (dist z x)) hpos
    have hxy_ne : x ≠ y := fun hxy ↦ (lt_min_iff.mp hzy).2.ne (hxy ▸ rfl)
    have hxy_lt : dist x y < ε := calc
      dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ = dist z x + dist z y := by rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add hzx (lt_min_iff.mp hzy).1
      _ = ε := add_halves ε
    exact ((hS hxS hyS hxy_ne).not_gt hxy_lt).elim

/-- **Fleissner's metric characterization of left-separation**: a metric space $X$ is
left-separated if and only if $X$ is $\sigma$-discrete. -/
theorem isLeftSeparated_iff_isSigmaDiscreteSubspace (X : Type*) [MetricSpace X] :
    IsLeftSeparated X ↔ IsSigmaDiscreteSubspace (Set.univ : Set X) := by
  classical
  constructor
  · intro hsep
    obtain ⟨r, hr, hclosed⟩ := isLeftSeparated_iff.mp hsep
    let _ : IsWellOrder X r := hr
    have hex : ∀ x : X, ∃ n : ℕ,
        Metric.ball x (1 / ((n : ℝ) + 1)) ⊆ {y : X | ¬ r y x} := fun x ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hclosed x).isOpen_compl x (irrefl_of r x)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n, (Metric.ball_subset_ball hn.le).trans hball⟩
    choose n hn using hex
    refine isSigmaDiscreteSubspace_iff.mpr ⟨fun k ↦ {x : X | n x = k}, ?_, fun k ↦ ?_⟩
    · ext x
      simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      exact ⟨n x, rfl⟩
    · refine Metric.discreteTopology_of_pairwise_le_dist (ε := 1 / ((k : ℝ) + 1)) (by positivity) ?_
      intro x hx y hy hne
      rcases trichotomous_of r x y with hxy | rfl | hyx
      · have hxnot : x ∉ Metric.ball y (1 / ((k : ℝ) + 1)) := by
          intro hmem
          have h1 : ¬ r x y := hn y (hy ▸ hmem)
          exact h1 hxy
        exact not_lt.mp (by simpa [Metric.mem_ball] using hxnot)
      · exact (hne rfl).elim
      · have hynot : y ∉ Metric.ball x (1 / ((k : ℝ) + 1)) := by
          intro hmem
          have h1 : ¬ r y x := hn x (hx ▸ hmem)
          exact h1 hyx
        rw [dist_comm]
        exact not_lt.mp (by simpa [Metric.mem_ball] using hynot)
  · intro hsig
    obtain ⟨F, hFcov, hFdisc⟩ := isSigmaDiscreteSubspace_iff.mp hsig
    let Cpair : ℕ → ℕ → Set X := fun n m ↦
      {x ∈ F n | Metric.ball x (1 / ((m : ℝ) + 1)) ∩ F n = {x}}
    let C : ℕ → Set X := fun k ↦ Cpair (Nat.unpair k).1 (Nat.unpair k).2
    have hC_sep : ∀ k : ℕ,
        (C k).Pairwise fun x y ↦ 1 / (((Nat.unpair k).2 : ℝ) + 1) ≤ dist x y := by
      intro k x hx y hy hne
      by_contra hlt
      push Not at hlt
      have hy_ball : y ∈ Metric.ball x (1 / (((Nat.unpair k).2 : ℝ) + 1)) ∩ F (Nat.unpair k).1 :=
        ⟨by simpa [Metric.mem_ball, dist_comm] using hlt, hy.1⟩
      rw [hx.2, mem_singleton_iff] at hy_ball
      exact hne hy_ball.symm
    have hC_cov : ⋃ k : ℕ, C k = Set.univ := by
      refine eq_univ_iff_forall.mpr fun x ↦ ?_
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hFcov ▸ mem_univ x)
      have : DiscreteTopology (F n) := hFdisc n
      obtain ⟨U, hUo, hUeq⟩ :=
        isOpen_induced_iff.mp (isOpen_discrete ({⟨x, hn⟩} : Set (F n)))
      have hxU : x ∈ U := by
        change (⟨x, hn⟩ : F n) ∈ Subtype.val ⁻¹' U
        rw [hUeq]
        exact mem_singleton _
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      refine mem_iUnion.mpr ⟨Nat.pair n m, ?_⟩
      simp only [C, Nat.unpair_pair, Cpair, mem_ofPred_eq]
      refine ⟨hn, Subset.antisymm ?_ (singleton_subset_iff.mpr
        ⟨Metric.mem_ball_self (by positivity), hn⟩)⟩
      intro y ⟨hyball, hyF⟩
      have hyU : (⟨y, hyF⟩ : F n) ∈ Subtype.val ⁻¹' U :=
        hball (Metric.ball_subset_ball hm.le hyball)
      rw [hUeq, mem_singleton_iff, Subtype.ext_iff] at hyU
      exact hyU
    have hex_layer : ∀ x : X, ∃ k : ℕ, x ∈ C k := fun x ↦ mem_iUnion.mp (hC_cov ▸ mem_univ x)
    let layer : X → ℕ := fun x ↦ Nat.find (hex_layer x)
    let r : X → X → Prop := fun y x ↦
      layer y < layer x ∨ (layer y = layer x ∧ WellOrderingRel y x)
    have hwo : IsWellOrder X WellOrderingRel := inferInstance
    have hr : IsWellOrder X r :=
      { trichotomous := fun a b hnab hnba ↦ by
          have hle1 : layer b ≤ layer a := le_of_not_gt fun hlt ↦ hnab (Or.inl hlt)
          have hle2 : layer a ≤ layer b := le_of_not_gt fun hlt ↦ hnba (Or.inl hlt)
          have h2 : layer a = layer b := le_antisymm hle2 hle1
          exact trichotomous_of WellOrderingRel a b
            |>.resolve_left (fun h ↦ hnab (Or.inr ⟨h2, h⟩))
            |>.resolve_right (fun h ↦ hnba (Or.inr ⟨h2.symm, h⟩))
        wf := by
          have hwf_lex : WellFounded (fun a b : X ↦
              Prod.Lex (· < ·) WellOrderingRel (layer a, a) (layer b, b)) :=
            InvImage.wf (fun x ↦ (layer x, x)) (WellFounded.prod_lex wellFounded_lt hwo.wf)
          have hsub : Subrelation r (fun a b : X ↦
              Prod.Lex (· < ·) WellOrderingRel (layer a, a) (layer b, b)) := by
            intro a b hab
            rcases hab with h1 | ⟨h2, h3⟩
            · exact Prod.Lex.left _ _ h1
            · rw [h2]; exact Prod.Lex.right _ h3
          exact hsub.wf hwf_lex }
    refine isLeftSeparated_iff.mpr ⟨r, hr, fun x ↦ ?_⟩
    have heq : {y : X | r y x} =
        (⋃ j ∈ Set.Iio (layer x), C j) ∪
          {y : X | layer y = layer x ∧ WellOrderingRel y x} := by
      ext y
      simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_Iio, exists_prop, r]
      constructor
      · rintro (hlt | ⟨heq, hwo_yx⟩)
        · exact Or.inl ⟨layer y, hlt, Nat.find_spec (hex_layer y)⟩
        · exact Or.inr ⟨heq, hwo_yx⟩
      · rintro (⟨j, hj, hyC⟩ | ⟨heq, hwo_yx⟩)
        · exact Or.inl ((Nat.find_min' (hex_layer y) hyC).trans_lt hj)
        · exact Or.inr ⟨heq, hwo_yx⟩
    rw [heq]
    refine ((Set.finite_Iio (layer x)).isClosed_biUnion fun j _ ↦
      isClosed_of_pairwise_le_dist (by positivity) (hC_sep j)).union ?_
    refine isClosed_of_pairwise_le_dist (ε := 1 / (((Nat.unpair (layer x)).2 : ℝ) + 1))
      (by positivity) ((hC_sep (layer x)).mono fun y hy ↦ ?_)
    exact hy.1 ▸ Nat.find_spec (hex_layer y)

/-- On infinite metric spaces, `TopologicalSpace.IsLeftSeparatedSpace` is equivalent to
$\sigma$-discreteness. -/
theorem isLeftSeparatedSpace_iff_isSigmaDiscreteSubspace (X : Type u)
    [MetricSpace X] [Infinite X] :
    IsLeftSeparatedSpace X ↔ IsSigmaDiscreteSubspace (Set.univ : Set X) :=
  (isLeftSeparated_iff_isLeftSeparatedSpace_of_hasPointCountableBasis
    (MetricSpace.hasPointCountableBasis X)).symm.trans
    (isLeftSeparated_iff_isSigmaDiscreteSubspace X)

end FleissnerMetric

end Papers.arxiv_2405_18431
