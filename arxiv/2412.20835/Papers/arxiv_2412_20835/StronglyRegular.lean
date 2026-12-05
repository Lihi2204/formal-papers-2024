module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Isaev, "A Constructive Approach to
   Complete Spaces", arXiv:2412.20835 (v1), https://arxiv.org/abs/2412.20835. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20835.Completion

/-!
# Strongly Regular Cover Spaces, Weakly Cauchy Filters, and Proper Bases

This module formalizes strongly rather-below relations and strong regularity for topological
spaces, precover spaces, cover spaces, uniform cover structures, and precover bases, together with
strongly Hausdorff spaces, weakly dense subsets, weakly proper and weakly Cauchy filters, strongly
Cauchy maps, unique strongly regular representatives of weakly Cauchy filters, and properness of
precover spaces and bases under standard Lean axioms.

All structural theorems are proved constructively along the paper's arguments (via `{Vᶜ, U}`,
`∅ ∉ F`, and explicit open-ball refinements), alongside classical equivalence theorems connecting
them to `CoverRatherBelow`, `RegularSpace`, `T2Space`, `Dense`, `IsProperFilter`, and
`IsCauchyFilter`.

## Main declarations

- `Papers.«arxiv-2412.20835».TopStronglyRatherBelow`,
  `Papers.«arxiv-2412.20835».IsTopStronglyRegular`: topological strong rather-below relation and
  strongly regular topological spaces.
- `Papers.«arxiv-2412.20835».CoverStronglyRatherBelow`,
  `Papers.«arxiv-2412.20835».IsStronglyRegularPrecover`,
  `Papers.«arxiv-2412.20835».IsStronglyRegularCover`: precover strong rather-below relation
  `IsCauchyCover {Vᶜ, U}` and strongly regular precover and cover spaces, with topological,
  metric, uniform, discrete, indiscrete, product, and subspace instances.
- `Papers.«arxiv-2412.20835».CoverSpace.strongReflect`,
  `Papers.«arxiv-2412.20835».StrongRegCovCat`,
  `Papers.«arxiv-2412.20835».strongRegReflectorAdjunction`: reflectiveness of strongly regular
  cover spaces in `CovCat`.
- `Papers.«arxiv-2412.20835».IsStronglyHausdorff`, `Papers.«arxiv-2412.20835».IsWeaklyDense`,
  `Papers.«arxiv-2412.20835».eq_of_eqOn_isWeaklyDense`: strongly Hausdorff spaces, weakly dense
  subsets, and uniqueness of continuous maps on weakly dense subsets.
- `Papers.«arxiv-2412.20835».IsWeaklyProperFilter`,
  `Papers.«arxiv-2412.20835».IsWeaklyCauchyFilter`,
  `Papers.«arxiv-2412.20835».IsStronglyCauchyMap`,
  `Papers.«arxiv-2412.20835».WeaklyCauchyFilter`,
  `Papers.«arxiv-2412.20835».IsStronglyRegularWeaklyCauchyFilter`,
  `Papers.«arxiv-2412.20835».strongRegularizeWeaklyCauchyFilter`,
  `Papers.«arxiv-2412.20835».StronglyRegularWeaklyCauchyFilter`: weakly Cauchy filters, strongly
  Cauchy maps, equivalence of weakly Cauchy filters, and unique strongly regular representatives.
- `Papers.«arxiv-2412.20835».IsProperPrecover`,
  `Papers.«arxiv-2412.20835».PrecoverBase.StronglyRatherBelow`,
  `Papers.«arxiv-2412.20835».PrecoverBase.IsStronglyRegular`,
  `Papers.«arxiv-2412.20835».PrecoverBase.IsStronglyProper`: proper precover spaces and strongly
  regular and strongly proper bases.

## Source correspondence

Corresponds to the first half of Section 6 (`\label{sec:strongly-regular}`, lines 1094–1270),
Section 7 proper precover spaces (line 1568), and Section 8 strongly regular and strongly proper
bases (lines 1895–1925) of `cover-spaces.tex` in `arXiv:2412.20835v1`:
- Strong rather-below relations (`\label{prop:rbs-props}`), strongly regular spaces, examples,
  reflectiveness, `\label{lem:rbs-point}`, and `\label{prop:u-strongly-regular}`: lines 1102–1162.
- Strongly Hausdorff spaces, weakly dense subsets (`\label{prop:weakly-dense-unique}`), weakly
  Cauchy filters, strongly Cauchy maps (`\label{lem:weakly-cauchy-filter-rb}`,
  `\label{prop:strongly-regular-minimal}`), and strongly regular representatives: lines 1164–1270.
- Proper precover spaces (line 1568) and strongly regular / proper bases (lines 1895–1925).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_20835

open CategoryTheory Filter Set Topology
open scoped Uniformity

universe u v w

/-! ### Strongly rather-below relations and strongly regular spaces
(`\label{prop:rbs-props}`, `\label{lem:rbs-point}`, `\label{prop:u-strongly-regular}`,
lines 1102–1162) -/

section TopStronglyRatherBelow
variable {X : Type u} [TopologicalSpace X]

/-- In a topological space `X`, `V` is topologically strongly rather below `U` if
`Set.univ = interior (Vᶜ) ∪ U`. -/
def TopStronglyRatherBelow (V U : Set X) : Prop := Set.univ = interior (Vᶜ) ∪ U
/-- Definitional equality for `TopStronglyRatherBelow`. -/
theorem topStronglyRatherBelow_def (V U : Set X) :
    TopStronglyRatherBelow V U = (Set.univ = interior (Vᶜ) ∪ U) := rfl
/-- Unfolding equivalence for `TopStronglyRatherBelow`. -/
@[grind =] theorem topStronglyRatherBelow_iff {V U : Set X} :
    TopStronglyRatherBelow V U ↔ Set.univ = interior (Vᶜ) ∪ U := Iff.rfl
/-- If `V` is topologically strongly rather below `U`, then `V ⊆ U`. -/
theorem TopStronglyRatherBelow.subset {V U : Set X} (h : TopStronglyRatherBelow V U) : V ⊆ U :=
  fun x hxV ↦ (h ▸ mem_univ x).elim (fun hxi ↦ False.elim (interior_subset hxi hxV)) id
/-- Monotonicity of `TopStronglyRatherBelow` in both arguments. -/
theorem TopStronglyRatherBelow.mono {V' V U U' : Set X} (hV : V' ⊆ V)
    (h : TopStronglyRatherBelow V U) (hU : U ⊆ U') : TopStronglyRatherBelow V' U' :=
  (univ_subset_iff.mp <| h.le.trans <|
    union_subset_union (interior_mono (compl_subset_compl.mpr hV)) hU).symm
/-- Classical equivalence between `TopStronglyRatherBelow V U` and `closure V ⊆ U`. -/
theorem topStronglyRatherBelow_iff_closure_subset {V U : Set X} :
    TopStronglyRatherBelow V U ↔ closure V ⊆ U := by
  refine ⟨fun h x hxcl ↦ ?_, fun h ↦ (eq_univ_iff_forall.mpr fun x ↦ ?_).symm⟩
  · rcases (h ▸ mem_univ x : x ∈ interior (Vᶜ) ∪ U) with hxi | hxU
    · obtain ⟨y, hyi, hyV⟩ := mem_closure_iff.mp hxcl (interior (Vᶜ)) isOpen_interior hxi
      exact False.elim (interior_subset hyi hyV)
    · exact hxU
  · exact (Classical.em (x ∈ closure V)).elim (fun hx ↦ Or.inr (h hx))
      fun hx ↦ Or.inl (by rwa [interior_compl])

end TopStronglyRatherBelow

/-- A topological space `X` is strongly regular if every open set `U` is the union of all open
sets `V` that are topologically strongly rather below `U`. -/
def IsTopStronglyRegular (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → U = ⋃₀ {V : Set X | IsOpen V ∧ TopStronglyRatherBelow V U}
/-- Definitional equality for `IsTopStronglyRegular`. -/
theorem isTopStronglyRegular_def (X : Type u) [TopologicalSpace X] : IsTopStronglyRegular X =
    (∀ U : Set X, IsOpen U → U = ⋃₀ {V : Set X | IsOpen V ∧ TopStronglyRatherBelow V U}) := rfl
/-- Pointwise characterization of `IsTopStronglyRegular`. -/
theorem isTopStronglyRegular_iff {X : Type u} [TopologicalSpace X] : IsTopStronglyRegular X ↔
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ TopStronglyRatherBelow V U :=
  ⟨fun h U hU _ hxU ↦ let ⟨V, ⟨hVo, hVrb⟩, hxV⟩ := h U hU ▸ hxU; ⟨V, hVo, hxV, hVrb⟩,
    fun h U hU ↦ Set.ext fun x ↦ ⟨fun hxU ↦ let ⟨V, hVo, hxV, hVrb⟩ := h U hU x hxU
      ⟨V, ⟨hVo, hVrb⟩, hxV⟩, fun ⟨_, ⟨_, hVrb⟩, hxV⟩ ↦ hVrb.subset hxV⟩⟩
/-- Classical equivalence between `IsTopStronglyRegular` and Mathlib's `RegularSpace`. -/
theorem isTopStronglyRegular_iff_regularSpace {X : Type u} [TopologicalSpace X] :
    IsTopStronglyRegular X ↔ RegularSpace X := by
  rw [← isTopRegular_iff_regularSpace, isTopStronglyRegular_iff, isTopRegular_iff]
  refine forall₂_congr fun U hU ↦ forall₂_congr fun x _ ↦ exists_congr fun V ↦ ?_
  rw [topStronglyRatherBelow_iff_closure_subset, topRatherBelow_iff_closure_subset_interior,
    hU.interior_eq]

section CoverStronglyRatherBelow
variable {X : Type u} [PrecoverSpace X]

/-- In a precover space `X`, `V` is strongly rather below `U` if `{Vᶜ, U}` is a Cauchy cover. -/
def CoverStronglyRatherBelow (V U : Set X) : Prop := IsCauchyCover {Vᶜ, U}
/-- Definitional equality for `CoverStronglyRatherBelow`. -/
theorem coverStronglyRatherBelow_def (V U : Set X) :
    CoverStronglyRatherBelow V U = IsCauchyCover {Vᶜ, U} := rfl
/-- Unfolding equivalence for `CoverStronglyRatherBelow`. -/
@[grind =] theorem coverStronglyRatherBelow_iff {V U : Set X} :
    CoverStronglyRatherBelow V U ↔ IsCauchyCover {Vᶜ, U} := Iff.rfl
/-- Classical equivalence between `CoverStronglyRatherBelow` and `CoverRatherBelow`. -/
theorem coverStronglyRatherBelow_iff_coverRatherBelow {V U : Set X} :
    CoverStronglyRatherBelow V U ↔ CoverRatherBelow V U :=
  coverRatherBelow_iff_pair_compl_mem.symm
/-- Constructively, if `V` is strongly rather below `U`, then `V` is rather below `U`. -/
theorem CoverStronglyRatherBelow.coverRatherBelow {V U : Set X}
    (h : CoverStronglyRatherBelow V U) : CoverRatherBelow V U := by
  refine IsCauchyCover.mono h fun W hW ↦ ?_; rcases hW with hWc | hWU
  · rw [hWc]; exact fun ⟨_, hxc, hxV⟩ ↦ False.elim (hxc hxV)
  · rw [mem_singleton_iff.mp hWU]; exact fun _ ↦ Subset.rfl
/-- Constructively, if `V` is strongly rather below `U`, then `V ⊆ U`. -/
theorem CoverStronglyRatherBelow.subset {V U : Set X} (h : CoverStronglyRatherBelow V U) :
    V ⊆ U := h.coverRatherBelow.subset
/-- Monotonicity of `CoverStronglyRatherBelow` in both arguments. -/
theorem CoverStronglyRatherBelow.mono {V' V U U' : Set X} (hV : V' ⊆ V)
    (h : CoverStronglyRatherBelow V U) (hU : U ⊆ U') : CoverStronglyRatherBelow V' U' := by
  refine h.of_refines fun W hW ↦ ?_; rcases hW with hWc | hWU
  · exact ⟨V'ᶜ, Or.inl rfl, hWc ▸ compl_subset_compl.mpr hV⟩
  · exact ⟨U', Or.inr rfl, (mem_singleton_iff.mp hWU).le.trans hU⟩
/-- Left anti-monotonicity of `CoverStronglyRatherBelow`. -/
theorem CoverStronglyRatherBelow.mono_left {V' V U : Set X} (hV : V' ⊆ V)
    (h : CoverStronglyRatherBelow V U) : CoverStronglyRatherBelow V' U := h.mono hV Subset.rfl
/-- Right monotonicity of `CoverStronglyRatherBelow`. -/
theorem CoverStronglyRatherBelow.mono_right {V U U' : Set X}
    (h : CoverStronglyRatherBelow V U) (hU : U ⊆ U') : CoverStronglyRatherBelow V U' :=
  h.mono Subset.rfl hU
/-- `CoverStronglyRatherBelow` is closed under pairwise intersections. -/
theorem CoverStronglyRatherBelow.inter {V V' U U' : Set X}
    (h : CoverStronglyRatherBelow V U) (h' : CoverStronglyRatherBelow V' U') :
    CoverStronglyRatherBelow (V ∩ V') (U ∩ U') := by
  refine (IsCauchyCover.inter h h').of_refines ?_; rintro _ ⟨W₁, hW₁, W₂, hW₂, rfl⟩
  rcases hW₁ with hW₁c | hW₁U
  · rw [hW₁c]; exact ⟨(V ∩ V')ᶜ, Or.inl rfl, fun _ hx hVV' ↦ hx.1 hVV'.1⟩
  · rw [mem_singleton_iff.mp hW₁U]; rcases hW₂ with hW₂c | hW₂U'
    · rw [hW₂c]; exact ⟨(V ∩ V')ᶜ, Or.inl rfl, fun _ hx hVV' ↦ hx.2 hVV'.2⟩
    · rw [mem_singleton_iff.mp hW₂U']; exact ⟨U ∩ U', Or.inr rfl, Subset.rfl⟩
/-- Every subset of a precover space is strongly rather below `Set.univ`. -/
@[simp] theorem CoverStronglyRatherBelow.univ_right (V : Set X) :
    CoverStronglyRatherBelow V Set.univ := isCauchyCover_of_univ_mem (Or.inr rfl)
/-- The empty set is strongly rather below every subset of a precover space. -/
@[simp] theorem CoverStronglyRatherBelow.empty_left (U : Set X) :
    CoverStronglyRatherBelow ∅ U := isCauchyCover_of_univ_mem (Or.inl compl_empty.symm)

end CoverStronglyRatherBelow

/-- Cover maps pull back the strong rather-below relation along preimages. -/
theorem IsCoverMap.coverStronglyRatherBelow_preimage {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] {f : X → Y} (hf : IsCoverMap f) {V U : Set Y}
    (hVU : CoverStronglyRatherBelow V U) : CoverStronglyRatherBelow (f ⁻¹' V) (f ⁻¹' U) := by
  refine (hf hVU).of_refines ?_; rintro _ ⟨W, hW, rfl⟩; rcases hW with hWc | hWU
  · rw [hWc]; exact ⟨(f ⁻¹' V)ᶜ, Or.inl rfl, Subset.rfl⟩
  · rw [mem_singleton_iff.mp hWU]; exact ⟨f ⁻¹' U, Or.inr rfl, Subset.rfl⟩

/-- A precover space `X` is strongly regular if for every Cauchy cover `C`, the subsets strongly
rather below some member of `C` form a Cauchy cover. -/
def IsStronglyRegularPrecover (X : Type u) [PrecoverSpace X] : Prop :=
  ∀ ⦃C : Set (Set X)⦄, IsCauchyCover C →
    IsCauchyCover {V : Set X | ∃ U ∈ C, CoverStronglyRatherBelow V U}
/-- Definitional equality for `IsStronglyRegularPrecover`. -/
theorem isStronglyRegularPrecover_def (X : Type u) [PrecoverSpace X] :
    IsStronglyRegularPrecover X = (∀ ⦃C : Set (Set X)⦄, IsCauchyCover C →
      IsCauchyCover {V : Set X | ∃ U ∈ C, CoverStronglyRatherBelow V U}) := rfl
/-- Unfolding equivalence for `IsStronglyRegularPrecover`. -/
theorem isStronglyRegularPrecover_iff {X : Type u} [PrecoverSpace X] :
    IsStronglyRegularPrecover X ↔ ∀ C : Set (Set X), IsCauchyCover C →
      IsCauchyCover {V : Set X | ∃ U ∈ C, CoverStronglyRatherBelow V U} := Iff.rfl
/-- Structure-explicit predicate asserting that `c : PrecoverSpace X` is strongly regular. -/
def PrecoverSpace.IsStronglyRegular {X : Type u} (c : PrecoverSpace X) : Prop :=
  @IsStronglyRegularPrecover X c
/-- Definitional equality for `PrecoverSpace.IsStronglyRegular`. -/
theorem PrecoverSpace.isStronglyRegular_def {X : Type u} (c : PrecoverSpace X) :
    c.IsStronglyRegular = (∀ ⦃C : Set (Set X)⦄, C ∈ c.cauchyCovers →
      {V : Set X | ∃ U ∈ C, @CoverStronglyRatherBelow X c V U} ∈ c.cauchyCovers) := rfl
/-- Every strongly regular precover space structure satisfies `PrecoverSpace.IsRegular`. -/
theorem IsStronglyRegularPrecover.isRegular {X : Type u} [inst : PrecoverSpace X]
    (h : IsStronglyRegularPrecover X) : inst.IsRegular :=
  fun _ hC ↦ (h hC).mono fun _ ⟨U, hUC, hVU⟩ ↦ ⟨U, hUC, hVU.coverRatherBelow⟩
/-- Upgrade a strongly regular `PrecoverSpace` to a `CoverSpace`. -/
@[instance_reducible]
def IsStronglyRegularPrecover.toCoverSpace {X : Type u} [inst : PrecoverSpace X]
    (h : IsStronglyRegularPrecover X) : CoverSpace X := h.isRegular.toCoverSpace
/-- Upgrade a `PrecoverSpace.IsStronglyRegular` witness to a `CoverSpace`. -/
@[instance_reducible]
def PrecoverSpace.IsStronglyRegular.toCoverSpace {X : Type u} {c : PrecoverSpace X}
    (hc : c.IsStronglyRegular) : CoverSpace X :=
  (IsStronglyRegularPrecover.isRegular (inst := c) hc).toCoverSpace

/-- Typeclass asserting that a cover space `X` satisfies strong regularity. -/
class IsStronglyRegularCover (X : Type u) [CoverSpace X] : Prop where
  /-- Strongly-rather-below shrinkings of any Cauchy cover form a Cauchy cover. -/
  stronglyRatherBelow_mem : ∀ ⦃C : Set (Set X)⦄, IsCauchyCover C →
    IsCauchyCover {V : Set X | ∃ U ∈ C, CoverStronglyRatherBelow V U}
/-- Strongly-rather-below shrinkings of any Cauchy cover in a strongly regular cover space form a
Cauchy cover. -/
theorem IsCauchyCover.stronglyRatherBelow {X : Type u} [CoverSpace X] [IsStronglyRegularCover X]
    {C : Set (Set X)} (hC : IsCauchyCover C) :
    IsCauchyCover {V : Set X | ∃ U ∈ C, CoverStronglyRatherBelow V U} :=
  IsStronglyRegularCover.stronglyRatherBelow_mem hC
/-- Unfolding characterization of `IsStronglyRegularCover`. -/
theorem isStronglyRegularCover_iff {X : Type u} [CoverSpace X] : IsStronglyRegularCover X ↔
    ∀ C : Set (Set X), IsCauchyCover C →
      IsCauchyCover {V : Set X | ∃ U ∈ C, CoverStronglyRatherBelow V U} :=
  ⟨fun h _ hC ↦ h.stronglyRatherBelow_mem hC, fun h ↦ ⟨h⟩⟩
/-- `IsStronglyRegularPrecover.toCoverSpace` satisfies `IsStronglyRegularCover`. -/
theorem IsStronglyRegularPrecover.isStronglyRegularCover {X : Type u} [inst : PrecoverSpace X]
    (h : IsStronglyRegularPrecover X) : @IsStronglyRegularCover X h.toCoverSpace :=
  @IsStronglyRegularCover.mk X h.toCoverSpace h
/-- Classical equivalence between `IsStronglyRegularPrecover` and `PrecoverSpace.IsRegular`. -/
theorem isStronglyRegularPrecover_iff_isRegular {X : Type u} [inst : PrecoverSpace X] :
    IsStronglyRegularPrecover X ↔ inst.IsRegular :=
  ⟨IsStronglyRegularPrecover.isRegular, fun h _ hC ↦
    IsCauchyCover.mono (h hC) fun _ ⟨U, hUC, hVU⟩ ↦
      ⟨U, hUC, coverStronglyRatherBelow_iff_coverRatherBelow.mpr hVU⟩⟩

/-! ### Examples of strongly regular cover spaces and reflectiveness in $\mathbf{Cov}$
(lines 1123–1144) -/

/-- If `X` is topologically strongly regular, `PrecoverSpace.ofTop X` is strongly regular. -/
theorem isStronglyRegularPrecover_ofTop_of_isTopStronglyRegular {X : Type u}
    [TopologicalSpace X] (hreg : IsTopStronglyRegular X) :
    @IsStronglyRegularPrecover X (PrecoverSpace.ofTop X) := by
  intro C hC x; obtain ⟨U, hUC, hUnhds⟩ := hC x
  obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hUnhds
  obtain ⟨V, hVo, hxV, hVO⟩ := isTopStronglyRegular_iff.mp hreg O hOo x hxO
  refine ⟨V, ⟨U, hUC, fun y ↦ ?_⟩, hVo.mem_nhds hxV⟩
  rcases (hVO ▸ mem_univ y : y ∈ interior (Vᶜ) ∪ O) with hyi | hyO
  · exact ⟨Vᶜ, Or.inl rfl, mem_of_superset (isOpen_interior.mem_nhds hyi) interior_subset⟩
  · exact ⟨U, Or.inr rfl, mem_of_superset (hOo.mem_nhds hyO) hOU⟩

/-- On `TopCover X`, `IsTopStronglyRegular X` implies `IsStronglyRegularPrecover (TopCover X)`. -/
theorem TopCover.isStronglyRegularPrecover_of_isTopStronglyRegular {X : Type u}
    [TopologicalSpace X] (hreg : IsTopStronglyRegular X) :
    IsStronglyRegularPrecover (TopCover X) :=
  isStronglyRegularPrecover_ofTop_of_isTopStronglyRegular hreg

instance (X : Type u) [TopologicalSpace X] [RegularSpace X] :
    IsStronglyRegularCover (TopCover X) :=
  ⟨TopCover.isStronglyRegularPrecover_of_isTopStronglyRegular
    (isTopStronglyRegular_iff_regularSpace.mpr inferInstance)⟩

/-- A `UniformCoverStructure` is strongly regular if every uniform cover `C` admits a uniform
cover `D` separating disjoint members from a refining member of `C`. -/
def UniformCoverStructure.IsStronglyRegular {X : Type u} (U : UniformCoverStructure X) : Prop :=
  ∀ ⦃C : Set (Set X)⦄, C ∈ U → ∃ D ∈ U, ∀ V ∈ D, ∃ U' ∈ C, ∀ W ∈ D, ¬ SetsOverlap W V ∨ W ⊆ U'
/-- Definitional equality for `UniformCoverStructure.IsStronglyRegular`. -/
theorem UniformCoverStructure.isStronglyRegular_def {X : Type u} (U : UniformCoverStructure X) :
    U.IsStronglyRegular = (∀ ⦃C : Set (Set X)⦄, C ∈ U →
      ∃ D ∈ U, ∀ V ∈ D, ∃ U' ∈ C, ∀ W ∈ D, ¬ SetsOverlap W V ∨ W ⊆ U') := rfl
/-- Unfolding equivalence for `UniformCoverStructure.IsStronglyRegular`. -/
theorem UniformCoverStructure.isStronglyRegular_iff {X : Type u} {U : UniformCoverStructure X} :
    U.IsStronglyRegular ↔
      ∀ C ∈ U, ∃ D ∈ U, ∀ V ∈ D, ∃ U' ∈ C, ∀ W ∈ D, ¬ SetsOverlap W V ∨ W ⊆ U' := Iff.rfl

/-- Every (pseudo)metric space induces a strongly regular uniform cover structure via `ε / 3`
open-ball refinements. -/
theorem UniformCoverStructure.isStronglyRegular_ofPseudoMetricSpace (X : Type u)
    [PseudoMetricSpace X] : (UniformCoverStructure.ofPseudoMetricSpace X).IsStronglyRegular := by
  rintro C ⟨ε, hε, hC⟩
  let D : Set (Set X) := Set.range fun x : X ↦ Metric.ball x (ε / 3)
  refine ⟨D, ⟨ε / 3, by linarith, Refines.refl D⟩, ?_⟩
  rintro _ ⟨x, rfl⟩; obtain ⟨U', hU'C, hU'sub⟩ := hC (mem_range_self x)
  refine ⟨U', hU'C, ?_⟩; rintro _ ⟨z, rfl⟩
  rcases le_or_gt (dist z x) (2 * ε / 3) with hzx | hzx
  · refine Or.inr fun y hy ↦ hU'sub ?_
    rw [Metric.mem_ball] at hy ⊢
    have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x; linarith
  · refine Or.inl fun ⟨w, hwz, hwx⟩ ↦ ?_
    rw [Metric.mem_ball] at hwz hwx
    have hle : dist z x ≤ dist z w + dist w x := dist_triangle z w x
    rw [dist_comm z w] at hle; linarith

/-- Every strongly regular `UniformCoverStructure` induces a strongly regular cover space. -/
theorem UniformCoverStructure.IsStronglyRegular.isStronglyRegularCover {X : Type u}
    {U : UniformCoverStructure X} (hU : U.IsStronglyRegular) :
    @IsStronglyRegularCover X U.toCoverSpace := by
  let c : CoverSpace X := U.toCoverSpace
  refine @IsStronglyRegularCover.mk X c <|
    precoverClosure_regular_of_subbase (B := U.uniformCovers)
      (r := @CoverStronglyRatherBelow X c.toPrecoverSpace)
      (@CoverStronglyRatherBelow.univ_right X c.toPrecoverSpace Set.univ)
      (fun _ _ _ hWV hVU ↦ @CoverStronglyRatherBelow.mono_right X c.toPrecoverSpace _ _ _ hWV hVU)
      (fun _ _ _ _ h₁ h₂ ↦ @CoverStronglyRatherBelow.inter X c.toPrecoverSpace _ _ _ _ h₁ h₂) ?_
  intro C hCU; obtain ⟨D, hDU, hstar⟩ := hU hCU
  refine PrecoverClosure.of_refines (PrecoverClosure.of_mem hDU) fun V hVD ↦ ?_
  obtain ⟨U', hU'C, hVU'⟩ := hstar V hVD
  refine ⟨V, ⟨U', hU'C, PrecoverClosure.of_mem (U.mem_of_refines hDU fun W hWD ↦ ?_)⟩, Subset.rfl⟩
  exact (hVU' W hWD).elim
    (fun hdisj ↦ ⟨Vᶜ, Or.inl rfl, fun x hxW hxV ↦ hdisj ⟨x, hxW, hxV⟩⟩)
    (fun hsub ↦ ⟨U', Or.inr rfl, hsub⟩)

/-- For any `PseudoMetricSpace X`, `CoverSpace.ofPseudoMetric X` is strongly regular. -/
theorem isStronglyRegularCover_ofPseudoMetric (X : Type u) [PseudoMetricSpace X] :
    @IsStronglyRegularCover X (CoverSpace.ofPseudoMetric X) :=
  (UniformCoverStructure.isStronglyRegular_ofPseudoMetricSpace X).isStronglyRegularCover

instance (X : Type u) [PseudoMetricSpace X] : IsStronglyRegularCover (MetricCover X) :=
  isStronglyRegularCover_ofPseudoMetric X
instance : IsStronglyRegularCover ℚ := isStronglyRegularCover_ofPseudoMetric ℚ
instance : IsStronglyRegularCover ℝ := isStronglyRegularCover_ofPseudoMetric ℝ
instance (n : ℕ) : IsStronglyRegularCover (EuclideanSpace ℝ (Fin n)) :=
  isStronglyRegularCover_ofPseudoMetric (EuclideanSpace ℝ (Fin n))

instance (X : Type u) : IsStronglyRegularCover (DiscreteCover X) where
  stronglyRatherBelow_mem _ hC := by
    rw [DiscreteCover.isCauchyCover_iff, isSetCover_iff] at hC ⊢
    intro x; obtain ⟨U, hUC, hxU⟩ := hC x; refine ⟨U, ⟨U, hUC, ?_⟩, hxU⟩
    rw [coverStronglyRatherBelow_iff, DiscreteCover.isCauchyCover_iff, isSetCover_iff]
    exact fun y ↦ (Classical.em (y ∈ U)).elim (fun hy ↦ ⟨U, Or.inr rfl, hy⟩)
      fun hy ↦ ⟨Uᶜ, Or.inl rfl, hy⟩

instance (X : Type u) : IsStronglyRegularCover (IndiscreteCover X) where
  stronglyRatherBelow_mem _ hC := by
    rw [IndiscreteCover.isCauchyCover_iff] at hC ⊢
    exact ⟨Set.univ, hC, CoverStronglyRatherBelow.univ_right Set.univ⟩

/-- Strongly regular precover structures are closed under arbitrary joins `sSup`. -/
theorem PrecoverSpace.isStronglyRegular_sSup {X : Type u} {S : Set (PrecoverSpace X)}
    (hS : ∀ c ∈ S, c.IsStronglyRegular) : (sSup S).IsStronglyRegular := by
  let s := sSup S
  refine precoverClosure_regular_of_subbase (r := @CoverStronglyRatherBelow X s)
    (@CoverStronglyRatherBelow.univ_right X s Set.univ)
    (fun _ _ _ hWV hVU ↦ @CoverStronglyRatherBelow.mono_right X s _ _ _ hWV hVU)
    (fun _ _ _ _ h₁ h₂ ↦ @CoverStronglyRatherBelow.inter X s _ _ _ _ h₁ h₂) ?_
  rintro C ⟨_, ⟨c, rfl⟩, _, ⟨hcS, rfl⟩, hCc⟩
  refine PrecoverClosure.of_refines (PrecoverClosure.of_mem (mem_biUnion hcS (hS c hcS hCc))) ?_
  exact fun V ⟨U, hUC, hVU⟩ ↦ ⟨V, ⟨U, hUC, le_sSup hcS hVU⟩, Subset.rfl⟩

/-- Induced cover space structure along `f : X → Y` preserves `IsStronglyRegularCover`. -/
theorem CoverSpace.isStronglyRegularCover_induced {X : Type u} {Y : Type v} (f : X → Y)
    (instY : CoverSpace Y) [hY : @IsStronglyRegularCover Y instY] :
    @IsStronglyRegularCover X (CoverSpace.induced f instY) := by
  let cX : CoverSpace X := CoverSpace.induced f instY
  have hf : @IsCoverMap X Y cX.toPrecoverSpace instY.toPrecoverSpace f :=
    isCoverMap_induced f instY.toPrecoverSpace
  exact @IsStronglyRegularCover.mk X cX fun _ hC ↦
    @IsCauchyCover.mono Y instY.toPrecoverSpace _ _
      (@IsCauchyCover.stronglyRatherBelow Y instY hY _ hC) fun W ⟨_, ⟨U, hUC, hVU⟩, hWV⟩ ↦
        ⟨f ⁻¹' W, ⟨U, hUC, @CoverStronglyRatherBelow.mono_right X cX.toPrecoverSpace _ _ _
          (@IsCoverMap.coverStronglyRatherBelow_preimage X Y cX.toPrecoverSpace
            instY.toPrecoverSpace f hf _ _ hWV) hVU⟩, Subset.rfl⟩

instance {X : Type u} [instX : CoverSpace X] [IsStronglyRegularCover X] (s : Set X) :
    IsStronglyRegularCover s :=
  CoverSpace.isStronglyRegularCover_induced (Subtype.val : s → X) instX

instance {X : Type u} {Y : Type v} [instX : CoverSpace X] [instY : CoverSpace Y]
    [IsStronglyRegularCover X] [IsStronglyRegularCover Y] : IsStronglyRegularCover (X × Y) where
  stronglyRatherBelow_mem := by
    change (PrecoverSpace.induced Prod.fst instX.toPrecoverSpace ⊔
      PrecoverSpace.induced Prod.snd instY.toPrecoverSpace).IsStronglyRegular
    rw [← sSup_pair]
    exact PrecoverSpace.isStronglyRegular_sSup (forall_mem_insert.mpr
      ⟨(CoverSpace.isStronglyRegularCover_induced Prod.fst instX).stronglyRatherBelow_mem,
        forall_eq.mpr
          (CoverSpace.isStronglyRegularCover_induced Prod.snd instY).stronglyRatherBelow_mem⟩)

instance {ι : Type u} {X : ι → Type v} [inst : ∀ i, CoverSpace (X i)]
    [∀ i, IsStronglyRegularCover (X i)] : IsStronglyRegularCover (∀ i, X i) where
  stronglyRatherBelow_mem :=
    PrecoverSpace.isStronglyRegular_sSup (S := Set.range _) (forall_mem_range.mpr fun i ↦
      (CoverSpace.isStronglyRegularCover_induced
        (fun x : ∀ j, X j ↦ x i) (inst i)).stronglyRatherBelow_mem)

/-- Strong-regularity reflection of a `CoverSpace X`, defined as the join in `PrecoverSpace X` of
all strongly regular precover structures contained in `c.toPrecoverSpace`. -/
@[instance_reducible]
def CoverSpace.strongReflect {X : Type u} (c : CoverSpace X) : CoverSpace X :=
  (PrecoverSpace.isStronglyRegular_sSup
    (S := {p : PrecoverSpace X | p ≤ c.toPrecoverSpace ∧ p.IsStronglyRegular})
    (fun _ hp ↦ hp.2)).toCoverSpace
/-- `c.strongReflect` satisfies `IsStronglyRegularCover`. -/
theorem CoverSpace.isStronglyRegularCover_strongReflect {X : Type u} (c : CoverSpace X) :
    @IsStronglyRegularCover X c.strongReflect :=
  @IsStronglyRegularCover.mk X c.strongReflect (PrecoverSpace.isStronglyRegular_sSup
    (S := {p : PrecoverSpace X | p ≤ c.toPrecoverSpace ∧ p.IsStronglyRegular}) (fun _ hp ↦ hp.2))
/-- The reflected strongly regular cover structure is coarser than or equal to `c`. -/
theorem CoverSpace.strongReflect_toPrecoverSpace_le {X : Type u} (c : CoverSpace X) :
    c.strongReflect.toPrecoverSpace ≤ c.toPrecoverSpace := sSup_le fun _ hp ↦ hp.1
/-- Universal order property of `CoverSpace.strongReflect` among strongly regular cover spaces. -/
theorem CoverSpace.le_strongReflect_iff {X : Type u} {c d : CoverSpace X}
    [hd : @IsStronglyRegularCover X d] :
    d.toPrecoverSpace ≤ c.strongReflect.toPrecoverSpace ↔
      d.toPrecoverSpace ≤ c.toPrecoverSpace :=
  ⟨fun h ↦ h.trans c.strongReflect_toPrecoverSpace_le,
    fun h ↦ le_sSup ⟨h, hd.stronglyRatherBelow_mem⟩⟩
/-- Strong reflection of an already strongly regular cover space equals itself. -/
@[simp] theorem CoverSpace.strongReflect_eq_self {X : Type u} (c : CoverSpace X)
    [hc : @IsStronglyRegularCover X c] : c.strongReflect = c :=
  CoverSpace.ext (congrArg (fun p : PrecoverSpace X ↦ p.cauchyCovers)
    (le_antisymm c.strongReflect_toPrecoverSpace_le
      ((@CoverSpace.le_strongReflect_iff X c c hc).mpr le_rfl)))
/-- The identity map `X → X` is a cover map from `c` to `c.strongReflect`. -/
theorem isCoverMap_id_strongReflect {X : Type u} (c : CoverSpace X) :
    @IsCoverMap X X c.toPrecoverSpace c.strongReflect.toPrecoverSpace id := by
  intro D hD; simpa using c.strongReflect_toPrecoverSpace_le hD
/-- Universal mapping property of `CoverSpace.strongReflect` into strongly regular spaces. -/
@[simp] theorem isCoverMap_strongReflect_iff {X : Type u} {Y : Type v} (c : CoverSpace X)
    [instY : CoverSpace Y] [IsStronglyRegularCover Y] {f : X → Y} :
    @IsCoverMap X Y c.strongReflect.toPrecoverSpace instY.toPrecoverSpace f ↔
      @IsCoverMap X Y c.toPrecoverSpace instY.toPrecoverSpace f := by
  let dX : CoverSpace X := CoverSpace.induced f instY
  have hdX : @IsStronglyRegularCover X dX := CoverSpace.isStronglyRegularCover_induced f instY
  rw [isCoverMap_iff_induced_le, isCoverMap_iff_induced_le,
    ← CoverSpace.induced_toPrecoverSpace f instY]
  exact @CoverSpace.le_strongReflect_iff X c dX hdX

/-- The full subcategory of `CovCat` consisting of strongly regular cover spaces. -/
abbrev StrongRegCovCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun X : CovCat.{u} ↦ IsStronglyRegularCover X)
instance (X : StrongRegCovCat.{u}) : IsStronglyRegularCover X.obj := X.property
/-- Construct an object of `StrongRegCovCat` from a strongly regular cover space. -/
def StrongRegCovCat.of (X : Type u) [CoverSpace X] [IsStronglyRegularCover X] :
    StrongRegCovCat.{u} := ⟨CovCat.of X, inferInstance⟩
/-- Full subcategory inclusion functor from `StrongRegCovCat` into `CovCat`. -/
def strongRegCovToCov : StrongRegCovCat.{u} ⥤ CovCat.{u} := ObjectProperty.ι _
/-- Fully faithful witness for `strongRegCovToCov`. -/
def strongRegCovToCovFullyFaithful : strongRegCovToCov.{u}.FullyFaithful :=
  ObjectProperty.fullyFaithfulι _
instance : strongRegCovToCov.{u}.Full := strongRegCovToCovFullyFaithful.full
instance : strongRegCovToCov.{u}.Faithful := strongRegCovToCovFullyFaithful.faithful

/-- Reflector functor sending each cover space in `CovCat` to its strong-regularity reflection. -/
def strongRegReflector : CovCat.{u} ⥤ StrongRegCovCat.{u} where
  obj X := @StrongRegCovCat.of X X.str.strongReflect
    (CoverSpace.isStronglyRegularCover_strongReflect X.str)
  map {X Y} f :=
    let hY := CoverSpace.isStronglyRegularCover_strongReflect Y.str
    let hf : @IsCoverMap X Y X.str.toPrecoverSpace Y.str.strongReflect.toPrecoverSpace f :=
      @IsCoverMap.comp X Y Y X.str.toPrecoverSpace Y.str.toPrecoverSpace
        Y.str.strongReflect.toPrecoverSpace id f (isCoverMap_id_strongReflect Y.str)
        f.hom.isCoverMap
    ObjectProperty.homMk ⟨@CoverMap.mk X Y X.str.strongReflect.toPrecoverSpace
      Y.str.strongReflect.toPrecoverSpace f
      ((@isCoverMap_strongReflect_iff X Y X.str Y.str.strongReflect hY f).mpr hf)⟩

/-- Adjunction `strongRegReflector ⊣ strongRegCovToCov` exhibiting `StrongRegCovCat` as a
reflective subcategory of `CovCat`. -/
def strongRegReflectorAdjunction : strongRegReflector.{u} ⊣ strongRegCovToCov.{u} where
  unit :=
    { app := fun X ↦ ⟨@CoverMap.mk X X X.str.toPrecoverSpace X.str.strongReflect.toPrecoverSpace
        id (isCoverMap_id_strongReflect X.str)⟩
      naturality := fun _ _ _ ↦ by ext; rfl }
  counit :=
    { app := fun Y ↦ ObjectProperty.homMk
        ⟨@CoverMap.mk Y.obj Y.obj Y.obj.str.strongReflect.toPrecoverSpace
          Y.obj.str.toPrecoverSpace id
          ((@isCoverMap_strongReflect_iff Y.obj Y.obj Y.obj.str Y.obj.str Y.property id).mpr
            (@isCoverMap_id Y.obj Y.obj.str.toPrecoverSpace))⟩
      naturality := fun _ _ _ ↦ by apply ObjectProperty.hom_ext; ext; rfl }
  left_triangle_components _ := by apply ObjectProperty.hom_ext; ext; rfl
  right_triangle_components _ := by ext; rfl

instance : Reflective strongRegCovToCov.{u} where
  L := strongRegReflector.{u}
  adj := strongRegReflectorAdjunction.{u}

/-- Point interpolation in a strongly regular cover space: every cover neighborhood `U` of `x`
admits a cover neighborhood `V` of `x` that is strongly rather below `U`. -/
theorem IsCoverNhds.exists_coverStronglyRatherBelow {X : Type u} [CoverSpace X]
    [IsStronglyRegularCover X] {x : X} {U : Set X} (hU : IsCoverNhds x U) :
    ∃ V : Set X, IsCoverNhds x V ∧ CoverStronglyRatherBelow V U := by
  obtain ⟨V', ⟨V, ⟨W, hWU, hVW⟩, hV'V⟩, hxV'⟩ :=
    (isCoverNhds_iff.mp hU).stronglyRatherBelow.stronglyRatherBelow.exists_mem x
  exact ⟨V, hV'V.coverRatherBelow.mono_left (singleton_subset_iff.mpr hxV'),
    hVW.mono_right (hWU (hVW.subset (hV'V.subset hxV')))⟩

/-- In a strongly regular cover space, `IsCoverNhds x U` holds iff
`CoverStronglyRatherBelow {x} U` holds. -/
theorem isCoverNhds_iff_singleton_stronglyRatherBelow {X : Type u} [CoverSpace X]
    [IsStronglyRegularCover X] {x : X} {U : Set X} :
    IsCoverNhds x U ↔ CoverStronglyRatherBelow {x} U :=
  ⟨fun hU ↦ let ⟨_, hVx, hVU⟩ := hU.exists_coverStronglyRatherBelow
    hVU.mono_left (singleton_subset_iff.mpr hVx.mem), fun h ↦ h.coverRatherBelow⟩

/-- In any cover space `X`, `CoverStronglyRatherBelow V U` implies `TopStronglyRatherBelow V U` in
the induced cover topology. -/
theorem CoverStronglyRatherBelow.topStronglyRatherBelow {X : Type u} [CoverSpace X]
    {V U : Set X} (h : CoverStronglyRatherBelow V U) :
    @TopStronglyRatherBelow X (CoverSpace.toTopologicalSpace X) V U := by
  let t : TopologicalSpace X := CoverSpace.toTopologicalSpace X
  refine (eq_univ_iff_forall.mpr fun x ↦ ?_).symm
  obtain ⟨O, ⟨W, hW, rfl⟩, hxO⟩ := h.coverInterior_image.exists_mem x
  rcases hW with hWc | hWU
  · rw [hWc] at hxO; exact Or.inl (coverInterior_def (Vᶜ) ▸ hxO)
  · rw [mem_singleton_iff.mp hWU] at hxO
    exact Or.inr ((@interior_subset X t U) (coverInterior_def U ▸ hxO))

/-- For every strongly regular cover space `X`, `CoverTop X` is topologically strongly regular. -/
theorem isTopStronglyRegular_coverTop (X : Type u) [CoverSpace X] [IsStronglyRegularCover X] :
    IsTopStronglyRegular (CoverTop X) := by
  rw [isTopStronglyRegular_iff]; intro U hUo x hxU
  obtain ⟨V, hVx, hVU⟩ := (hUo x hxU).exists_coverStronglyRatherBelow
  exact ⟨coverInterior V, @isOpen_interior (CoverTop X) _ V, mem_coverInterior_iff.mpr hVx,
    (hVU.mono_left (@interior_subset (CoverTop X) _ V)).topStronglyRatherBelow⟩

/-! ### Strongly Hausdorff spaces, weakly dense subsets, and weakly Cauchy filters
(`\label{prop:weakly-dense-unique}`, `\label{lem:weakly-cauchy-filter-rb}`,
`\label{prop:strongly-regular-minimal}`, lines 1164–1270) -/

/-- A topological space `X` is strongly Hausdorff if any two points `x, y` whose neighborhoods
always satisfy `U ∩ V ≠ ∅` are equal. -/
def IsStronglyHausdorff (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, (∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 y, U ∩ V ≠ ∅) → x = y
/-- Definitional equality for `IsStronglyHausdorff`. -/
theorem isStronglyHausdorff_def (X : Type u) [TopologicalSpace X] :
    IsStronglyHausdorff X = (∀ ⦃x y : X⦄, (∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 y, U ∩ V ≠ ∅) → x = y) := rfl
/-- Unfolding equivalence for `IsStronglyHausdorff`. -/
theorem isStronglyHausdorff_iff {X : Type u} [TopologicalSpace X] :
    IsStronglyHausdorff X ↔ ∀ x y : X, (∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 y, U ∩ V ≠ ∅) → x = y := Iff.rfl
/-- Classical equivalence between `IsStronglyHausdorff` and Mathlib's `T2Space`. -/
theorem isStronglyHausdorff_iff_t2Space {X : Type u} [TopologicalSpace X] :
    IsStronglyHausdorff X ↔ T2Space X := by
  rw [isStronglyHausdorff_iff, t2_iff_nhds]
  simp only [Filter.inf_neBot_iff, Set.nonempty_iff_ne_empty]

/-- Constructively, every separated strongly regular cover space has a strongly Hausdorff
underlying topological space `CoverTop X`. -/
theorem isStronglyHausdorff_coverTop (X : Type u) [CoverSpace X] [IsStronglyRegularCover X]
    [IsSeparatedCover X] : IsStronglyHausdorff (CoverTop X) := by
  intro x y hxy; refine PointsEquiv.eq (X := X) (pointsEquiv_iff.mpr fun C hC ↦ ?_)
  obtain ⟨U, hUC, hxU⟩ := hC.exists_isCoverNhds x
  obtain ⟨V, hxV, hVU⟩ := hxU.exists_coverStronglyRatherBelow
  obtain ⟨O, ⟨W, hW, rfl⟩, hyO⟩ := hVU.coverInterior_image.exists_mem y
  rcases hW with hWc | hWU
  · rw [hWc] at hyO
    exact False.elim (hxy V (CoverTop.mem_nhds_iff.mpr hxV) (Vᶜ)
      (CoverTop.mem_nhds_iff.mpr (mem_coverInterior_iff.mp hyO)) (inter_compl_self V))
  · rw [mem_singleton_iff.mp hWU] at hyO
    exact ⟨U, hUC, hxU.mem, (mem_coverInterior_iff.mp hyO).mem⟩

section WeaklyDense
variable {X : Type u} [TopologicalSpace X]

/-- A subset `S` of a topological space `X` is weakly dense if every open set `U` satisfying
`U ∩ S = ∅` is empty. -/
def IsWeaklyDense (S : Set X) : Prop := ∀ ⦃U : Set X⦄, IsOpen U → U ∩ S = ∅ → U = ∅
/-- Definitional equality for `IsWeaklyDense`. -/
theorem isWeaklyDense_def (S : Set X) :
    IsWeaklyDense S = (∀ ⦃U : Set X⦄, IsOpen U → U ∩ S = ∅ → U = ∅) := rfl
/-- Unfolding equivalence for `IsWeaklyDense`. -/
theorem isWeaklyDense_iff {S : Set X} :
    IsWeaklyDense S ↔ ∀ U : Set X, IsOpen U → U ∩ S = ∅ → U = ∅ := Iff.rfl
/-- Every dense subset of a topological space is constructively weakly dense. -/
theorem Dense.isWeaklyDense {S : Set X} (hS : Dense S) : IsWeaklyDense S :=
  fun U hUo hUS ↦ eq_empty_iff_forall_notMem.mpr fun x hxU ↦ by
    obtain ⟨y, hy⟩ := hS.inter_open_nonempty U hUo ⟨x, hxU⟩; rw [hUS] at hy; exact hy
/-- Classical equivalence between `IsWeaklyDense` and `Dense`. -/
theorem isWeaklyDense_iff_dense {S : Set X} : IsWeaklyDense S ↔ Dense S := by
  refine ⟨fun h ↦ dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_, Dense.isWeaklyDense⟩
  rw [nonempty_iff_ne_empty] at hUne ⊢; exact fun hUS ↦ hUne (h hUo hUS)

end WeaklyDense

/-- A map `f : X → Y` into a topological space has weakly dense range if `Set.range f` is weakly
dense. -/
def IsWeaklyDenseRange {X : Type u} {Y : Type v} [TopologicalSpace Y] (f : X → Y) : Prop :=
  IsWeaklyDense (Set.range f)
/-- A subset `S` of a precover space `X` is weakly dense if it is weakly dense in the induced
cover topology. -/
def IsCoverWeaklyDense {X : Type u} [PrecoverSpace X] (S : Set X) : Prop :=
  @IsWeaklyDense X (CoverSpace.toTopologicalSpace X) S
/-- Definitional equality for `IsCoverWeaklyDense`. -/
theorem isCoverWeaklyDense_def {X : Type u} [PrecoverSpace X] (S : Set X) :
    IsCoverWeaklyDense S = @IsWeaklyDense X (CoverSpace.toTopologicalSpace X) S := rfl
/-- Unfolding characterization of `IsCoverWeaklyDense` via `IsCoverOpen`. -/
theorem isCoverWeaklyDense_iff {X : Type u} [PrecoverSpace X] {S : Set X} :
    IsCoverWeaklyDense S ↔ ∀ U : Set X, IsCoverOpen U → U ∩ S = ∅ → U = ∅ := by
  rw [isCoverWeaklyDense_def, @isWeaklyDense_iff X (CoverSpace.toTopologicalSpace X)]
  exact forall_congr' fun _ ↦ imp_congr_left isOpen_toTopologicalSpace_iff
/-- Every cover-dense subset of a cover space is cover-weakly-dense. -/
theorem IsCoverDense.isCoverWeaklyDense {X : Type u} [CoverSpace X] {S : Set X}
    (hS : IsCoverDense S) : IsCoverWeaklyDense S :=
  @Dense.isWeaklyDense X (CoverSpace.toTopologicalSpace X) S (isCoverDense_iff_dense.mp hS)
/-- A map `f : X → Y` into a precover space has cover-weakly-dense range if `Set.range f` is
cover-weakly-dense. -/
def IsCoverWeaklyDenseRange {X : Type u} {Y : Type v} [PrecoverSpace Y] (f : X → Y) : Prop :=
  IsCoverWeaklyDense (Set.range f)
/-- Definitional equality for `IsCoverWeaklyDenseRange`. -/
theorem isCoverWeaklyDenseRange_def {X : Type u} {Y : Type v} [PrecoverSpace Y] (f : X → Y) :
    IsCoverWeaklyDenseRange f = IsCoverWeaklyDense (Set.range f) := rfl
/-- Unfolding equivalence for `IsCoverWeaklyDenseRange`. -/
theorem isCoverWeaklyDenseRange_iff {X : Type u} {Y : Type v} [PrecoverSpace Y] {f : X → Y} :
    IsCoverWeaklyDenseRange f ↔ IsCoverWeaklyDense (Set.range f) := Iff.rfl

/-- Two continuous maps into a strongly Hausdorff topological space `Y` that agree on a weakly
dense subset `S` of `X` are equal. -/
theorem eq_of_eqOn_isWeaklyDense {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsStronglyHausdorff Y)
    {S : Set X} (hS : IsWeaklyDense S) {f g : X → Y}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x ∈ S, f x = g x) : f = g := by
  funext x; refine hY fun U hU V hV hUV ↦ ?_
  obtain ⟨U', hU'U, hU'o, hfxU'⟩ := mem_nhds_iff.mp hU
  obtain ⟨V', hV'V, hV'o, hgxV'⟩ := mem_nhds_iff.mp hV
  have hWS : (f ⁻¹' U' ∩ g ⁻¹' V') ∩ S = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x' ⟨⟨hfx', hgx'⟩, hx'S⟩ ↦ by
      have hmem : f x' ∈ U ∩ V := ⟨hU'U hfx', hfg x' hx'S ▸ hV'V hgx'⟩
      rw [hUV] at hmem; exact hmem
  exact eq_empty_iff_forall_notMem.mp
    (hS ((hU'o.preimage hf).inter (hV'o.preimage hg)) hWS) x ⟨hfxU', hgxV'⟩

/-- Two Cauchy maps into a separated strongly regular cover space that agree on a
cover-weakly-dense subset are equal. -/
theorem IsCauchyMap.eq_of_eqOn_isCoverWeaklyDense {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] [IsStronglyRegularCover Y] [IsSeparatedCover Y]
    {S : Set X} (hS : IsCoverWeaklyDense S) {f g : X → Y}
    (hf : IsCauchyMap f) (hg : IsCauchyMap g) (hfg : ∀ x ∈ S, f x = g x) : f = g :=
  @eq_of_eqOn_isWeaklyDense (CoverTop X) (CoverTop Y) _ _ (isStronglyHausdorff_coverTop Y)
    S hS f g hf.continuous_coverTop hg.continuous_coverTop hfg

/-- Cancellation of Cauchy maps into a separated strongly regular cover space along a map with
cover-weakly-dense range. -/
theorem IsCauchyMap.eq_of_comp_isCoverWeaklyDenseRange {X : Type u} {Y : Type v} {Z : Type w}
    [CoverSpace Y] [CoverSpace Z] [IsStronglyRegularCover Z] [IsSeparatedCover Z]
    {e : X → Y} (he : IsCoverWeaklyDenseRange e) {f g : Y → Z}
    (hf : IsCauchyMap f) (hg : IsCauchyMap g) (hfg : f ∘ e = g ∘ e) : f = g := by
  refine hf.eq_of_eqOn_isCoverWeaklyDense he hg ?_; rintro _ ⟨x, rfl⟩; exact congrFun hfg x

section WeaklyProperFilter
variable {X : Type u}

/-- A filter `F` on `X` is weakly proper if the empty set does not belong to `F`. -/
def IsWeaklyProperFilter (F : Filter X) : Prop := ∅ ∉ F
/-- Definitional equality for `IsWeaklyProperFilter`. -/
theorem isWeaklyProperFilter_def (F : Filter X) : IsWeaklyProperFilter F = (∅ ∉ F) := rfl
/-- Unfolding equivalence for `IsWeaklyProperFilter`. -/
theorem isWeaklyProperFilter_iff {F : Filter X} : IsWeaklyProperFilter F ↔ ∅ ∉ F := Iff.rfl
/-- Every proper filter is constructively weakly proper. -/
theorem IsProperFilter.isWeaklyProperFilter {F : Filter X} (hF : IsProperFilter F) :
    IsWeaklyProperFilter F := hF.empty_notMem
/-- Classical equivalence between `IsWeaklyProperFilter` and `IsProperFilter`. -/
theorem isWeaklyProperFilter_iff_isProperFilter {F : Filter X} :
    IsWeaklyProperFilter F ↔ IsProperFilter F := isProperFilter_iff_empty_notMem.symm
/-- If `F` is weakly proper and `V ∈ F`, then `Vᶜ ∉ F`. -/
theorem IsWeaklyProperFilter.notMem_compl {F : Filter X} (hF : IsWeaklyProperFilter F)
    {V : Set X} (hV : V ∈ F) : Vᶜ ∉ F := fun hVc ↦ hF (inter_compl_self V ▸ inter_mem hV hVc)
/-- Any subfilter `F.sets ⊆ G.sets` of a weakly proper filter `G` is weakly proper. -/
theorem IsWeaklyProperFilter.mono_sets {F G : Filter X} (hG : IsWeaklyProperFilter G)
    (hFG : F.sets ⊆ G.sets) : IsWeaklyProperFilter F := fun h ↦ hG (hFG h)
/-- Pushforward of a weakly proper filter along any map is constructively weakly proper. -/
theorem IsWeaklyProperFilter.map {Y : Type v} {F : Filter X} (hF : IsWeaklyProperFilter F)
    (f : X → Y) : IsWeaklyProperFilter (Filter.map f F) := fun h ↦ hF (mem_map.mp h)

end WeaklyProperFilter

section WeaklyCauchyFilterSection
variable {X : Type u} [PrecoverSpace X]

/-- A weakly Cauchy filter on a precover space `X` is a weakly proper filter satisfying the
Cauchy cover condition. -/
def IsWeaklyCauchyFilter (F : Filter X) : Prop :=
  IsWeaklyProperFilter F ∧ SatisfiesCauchyCondition F
/-- Definitional equality for `IsWeaklyCauchyFilter`. -/
theorem isWeaklyCauchyFilter_def (F : Filter X) :
    IsWeaklyCauchyFilter F = (IsWeaklyProperFilter F ∧ SatisfiesCauchyCondition F) := rfl
/-- Unfolding equivalence for `IsWeaklyCauchyFilter`. -/
theorem isWeaklyCauchyFilter_iff {F : Filter X} : IsWeaklyCauchyFilter F ↔
    IsWeaklyProperFilter F ∧ ∀ C : Set (Set X), IsCauchyCover C → ∃ U ∈ C, U ∈ F := Iff.rfl
/-- Every weakly Cauchy filter is weakly proper. -/
theorem IsWeaklyCauchyFilter.isWeaklyProperFilter {F : Filter X} (hF : IsWeaklyCauchyFilter F) :
    IsWeaklyProperFilter F := hF.1
/-- Every weakly Cauchy filter satisfies the Cauchy cover condition. -/
theorem IsWeaklyCauchyFilter.satisfiesCauchyCondition {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) : SatisfiesCauchyCondition F := hF.2
/-- Every Cauchy cover contains a member of any weakly Cauchy filter. -/
theorem IsWeaklyCauchyFilter.exists_mem_of_isCauchyCover {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) {C : Set (Set X)} (hC : IsCauchyCover C) : ∃ U ∈ C, U ∈ F :=
  hF.2 hC
/-- Every Cauchy filter is constructively a weakly Cauchy filter. -/
theorem IsCauchyFilter.isWeaklyCauchyFilter {F : Filter X} (hF : IsCauchyFilter F) :
    IsWeaklyCauchyFilter F :=
  ⟨hF.isProperFilter.isWeaklyProperFilter, hF.satisfiesCauchyCondition⟩
/-- Classical equivalence between `IsWeaklyCauchyFilter` and `IsCauchyFilter`. -/
theorem isWeaklyCauchyFilter_iff_isCauchyFilter {F : Filter X} :
    IsWeaklyCauchyFilter F ↔ IsCauchyFilter F :=
  and_congr_left' isWeaklyProperFilter_iff_isProperFilter
/-- Subbase characterization of weakly Cauchy filters when `cauchyCovers = precoverClosure B`. -/
theorem isWeaklyCauchyFilter_iff_of_cauchyCovers_eq_precoverClosure {B : Set (Set (Set X))}
    (hB : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B)
    {F : Filter X} (hF : IsWeaklyProperFilter F) :
    IsWeaklyCauchyFilter F ↔ ∀ C ∈ B, ∃ U ∈ C, U ∈ F := by
  refine ⟨fun h C hCB ↦ h.exists_mem_of_isCauchyCover ?_, fun h ↦ ?_⟩
  · rw [← mem_cauchyCovers_iff, hB]; exact subset_precoverClosure B hCB
  · refine ⟨hF, satisfiesCauchyCondition_iff_inter_nonempty.mpr fun C hC ↦ ?_⟩
    have hC' : C ∈ precoverClosure B := by rwa [← hB, mem_cauchyCovers_iff]
    exact precoverClosure_filter_nonempty
      (fun D hDB ↦ let ⟨U, hUD, hUF⟩ := h D hDB; ⟨U, hUF, hUD⟩) C hC'

/-- Equivalence of weakly Cauchy filters via `CauchyFilterEquiv`. -/
abbrev WeaklyCauchyFilterEquiv (F G : Filter X) : Prop := CauchyFilterEquiv F G
/-- Two weakly Cauchy filters `F` and `G` are equivalent iff `F ⊔ G` is weakly Cauchy. -/
theorem cauchyFilterEquiv_iff_isWeaklyCauchyFilter_sup {F G : Filter X}
    (hF : IsWeaklyCauchyFilter F) : CauchyFilterEquiv F G ↔ IsWeaklyCauchyFilter (F ⊔ G) :=
  ⟨fun h ↦ ⟨hF.isWeaklyProperFilter.mono_sets inter_subset_left, h⟩, fun h ↦ h.2⟩
/-- Every weakly Cauchy filter is equivalent to itself. -/
theorem IsWeaklyCauchyFilter.cauchyFilterEquiv_refl {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) : CauchyFilterEquiv F F :=
  hF.satisfiesCauchyCondition.cauchyFilterEquiv_refl
/-- If `F` is weakly Cauchy and `F.sets ⊆ G.sets`, then `F` and `G` are Cauchy-equivalent. -/
theorem cauchyFilterEquiv_of_sets_subset_left_of_isWeaklyCauchyFilter {F G : Filter X}
    (hF : IsWeaklyCauchyFilter F) (hFG : F.sets ⊆ G.sets) : CauchyFilterEquiv F G :=
  fun _ hC ↦ let ⟨U, hUC, hUF⟩ := hF.exists_mem_of_isCauchyCover hC; ⟨U, hUC, hUF, hFG hUF⟩
/-- If `G` is weakly Cauchy and `G.sets ⊆ F.sets`, then `F` and `G` are Cauchy-equivalent. -/
theorem cauchyFilterEquiv_of_sets_subset_right_of_isWeaklyCauchyFilter {F G : Filter X}
    (hG : IsWeaklyCauchyFilter G) (hGF : G.sets ⊆ F.sets) : CauchyFilterEquiv F G :=
  (cauchyFilterEquiv_of_sets_subset_left_of_isWeaklyCauchyFilter hG hGF).symm
/-- Constructive transfer of membership along `CoverStronglyRatherBelow` across equivalent
filters when `F` is weakly proper (`∅ ∉ F`). -/
theorem CauchyFilterEquiv.mem_of_coverStronglyRatherBelow {F G : Filter X}
    (hF : IsWeaklyProperFilter F) (hFG : CauchyFilterEquiv F G)
    {V U : Set X} (hVU : CoverStronglyRatherBelow V U) (hVF : V ∈ F) : U ∈ G := by
  obtain ⟨W, hW, hWF, hWG⟩ := hFG hVU; rcases hW with hWc | hWU
  · rw [hWc] at hWF; exact False.elim (hF.notMem_compl hVF hWF)
  · rwa [mem_singleton_iff.mp hWU] at hWG

/-- A weakly Cauchy filter `F` on a precover space `X` is strongly regular if every `U ∈ F`
admits `V ∈ F` that is strongly rather below `U`. -/
def IsStronglyRegularWeaklyCauchyFilter (F : Filter X) : Prop :=
  IsWeaklyCauchyFilter F ∧ ∀ ⦃U : Set X⦄, U ∈ F → ∃ V ∈ F, CoverStronglyRatherBelow V U
/-- Definitional equality for `IsStronglyRegularWeaklyCauchyFilter`. -/
theorem isStronglyRegularWeaklyCauchyFilter_def (F : Filter X) :
    IsStronglyRegularWeaklyCauchyFilter F = (IsWeaklyCauchyFilter F ∧
      ∀ ⦃U : Set X⦄, U ∈ F → ∃ V ∈ F, CoverStronglyRatherBelow V U) := rfl
/-- Unfolding equivalence for `IsStronglyRegularWeaklyCauchyFilter`. -/
theorem isStronglyRegularWeaklyCauchyFilter_iff {F : Filter X} :
    IsStronglyRegularWeaklyCauchyFilter F ↔
      IsWeaklyCauchyFilter F ∧ ∀ U ∈ F, ∃ V ∈ F, CoverStronglyRatherBelow V U := Iff.rfl
/-- Every strongly regular weakly Cauchy filter is weakly Cauchy. -/
theorem IsStronglyRegularWeaklyCauchyFilter.isWeaklyCauchyFilter {F : Filter X}
    (hF : IsStronglyRegularWeaklyCauchyFilter F) : IsWeaklyCauchyFilter F := hF.1
/-- Every strongly regular weakly Cauchy filter is weakly proper. -/
theorem IsStronglyRegularWeaklyCauchyFilter.isWeaklyProperFilter {F : Filter X}
    (hF : IsStronglyRegularWeaklyCauchyFilter F) : IsWeaklyProperFilter F :=
  hF.1.isWeaklyProperFilter
/-- Strong-regularity interpolation for a strongly regular weakly Cauchy filter. -/
theorem IsStronglyRegularWeaklyCauchyFilter.exists_coverStronglyRatherBelow {F : Filter X}
    (hF : IsStronglyRegularWeaklyCauchyFilter F) {U : Set X} (hU : U ∈ F) :
    ∃ V ∈ F, CoverStronglyRatherBelow V U := hF.2 hU
/-- Classical equivalence between `IsStronglyRegularWeaklyCauchyFilter` and
`IsRegularCauchyFilter`. -/
theorem isStronglyRegularWeaklyCauchyFilter_iff_isRegularCauchyFilter {F : Filter X} :
    IsStronglyRegularWeaklyCauchyFilter F ↔ IsRegularCauchyFilter F := by
  rw [isStronglyRegularWeaklyCauchyFilter_iff, isRegularCauchyFilter_iff,
    isWeaklyCauchyFilter_iff_isCauchyFilter]
  refine and_congr_right fun _ ↦ forall₂_congr fun U _ ↦ exists_congr fun V ↦ ?_
  rw [coverStronglyRatherBelow_iff_coverRatherBelow]
/-- Minimality of strongly regular weakly Cauchy filters under set inclusion: if `F` is strongly
regular weakly Cauchy and equivalent to `G`, then `F.sets ⊆ G.sets`. -/
theorem IsStronglyRegularWeaklyCauchyFilter.sets_subset_of_cauchyFilterEquiv {F G : Filter X}
    (hF : IsStronglyRegularWeaklyCauchyFilter F) (hFG : CauchyFilterEquiv F G) :
    F.sets ⊆ G.sets := fun _ hU ↦
  let ⟨_, hVF, hVU⟩ := hF.exists_coverStronglyRatherBelow hU
  hFG.mem_of_coverStronglyRatherBelow hF.isWeaklyProperFilter hVU hVF
/-- `Filter` order version of `sets_subset_of_cauchyFilterEquiv` (`G ≤ F`). -/
theorem IsStronglyRegularWeaklyCauchyFilter.ge_of_cauchyFilterEquiv {F G : Filter X}
    (hF : IsStronglyRegularWeaklyCauchyFilter F) (hFG : CauchyFilterEquiv F G) : G ≤ F :=
  hF.sets_subset_of_cauchyFilterEquiv hFG
/-- Any two equivalent strongly regular weakly Cauchy filters are equal. -/
theorem IsStronglyRegularWeaklyCauchyFilter.eq_of_cauchyFilterEquiv {F G : Filter X}
    (hF : IsStronglyRegularWeaklyCauchyFilter F) (hG : IsStronglyRegularWeaklyCauchyFilter G)
    (hFG : CauchyFilterEquiv F G) : F = G :=
  Filter.ext <| Set.ext_iff.mp <| Subset.antisymm
    (hF.sets_subset_of_cauchyFilterEquiv hFG) (hG.sets_subset_of_cauchyFilterEquiv hFG.symm)

/-- Set-theoretic intersection of all weakly Cauchy subfilters `G.sets ⊆ F.sets` of `F`. -/
def strongRegularizeWeaklyCauchyFilter (F : Filter X) : Filter X where
  sets := {U : Set X | ∀ G : Filter X, IsWeaklyCauchyFilter G → G.sets ⊆ F.sets → U ∈ G}
  univ_sets _ _ _ := univ_mem
  sets_of_superset hU hUV G hG hGF := mem_of_superset (hU G hG hGF) hUV
  inter_sets hU hV G hG hGF := inter_mem (hU G hG hGF) (hV G hG hGF)
/-- Underlying member sets of `strongRegularizeWeaklyCauchyFilter F`. -/
theorem strongRegularizeWeaklyCauchyFilter_sets (F : Filter X) :
    (strongRegularizeWeaklyCauchyFilter F).sets =
      {U : Set X | ∀ G : Filter X, IsWeaklyCauchyFilter G → G.sets ⊆ F.sets → U ∈ G} := rfl
/-- Membership characterization for `strongRegularizeWeaklyCauchyFilter F`. -/
@[simp, grind =] theorem mem_strongRegularizeWeaklyCauchyFilter_iff {F : Filter X} {U : Set X} :
    U ∈ strongRegularizeWeaklyCauchyFilter F ↔
      ∀ G : Filter X, IsWeaklyCauchyFilter G → G.sets ⊆ F.sets → U ∈ G := Iff.rfl
/-- If `F` is weakly Cauchy, `(strongRegularizeWeaklyCauchyFilter F).sets ⊆ F.sets`. -/
theorem strongRegularizeWeaklyCauchyFilter_sets_subset {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) : (strongRegularizeWeaklyCauchyFilter F).sets ⊆ F.sets :=
  fun _ hU ↦ hU F hF Subset.rfl

private def strongDoubleShrinkFilter (F : Filter X) : Filter X where
  sets := {U : Set X |
    ∃ W ∈ F, ∃ V : Set X, CoverStronglyRatherBelow W V ∧ CoverStronglyRatherBelow V U}
  univ_sets := ⟨Set.univ, univ_mem, Set.univ,
    CoverStronglyRatherBelow.univ_right _, CoverStronglyRatherBelow.univ_right _⟩
  sets_of_superset := fun ⟨W, hWF, V, hWV, hVU⟩ hUU' ↦ ⟨W, hWF, V, hWV, hVU.mono_right hUU'⟩
  inter_sets := fun ⟨W₁, hW₁, V₁, hWV₁, hVU₁⟩ ⟨W₂, hW₂, V₂, hWV₂, hVU₂⟩ ↦
    ⟨W₁ ∩ W₂, inter_mem hW₁ hW₂, V₁ ∩ V₂, hWV₁.inter hWV₂, hVU₁.inter hVU₂⟩

private theorem strongDoubleShrinkFilter_sets_subset (F : Filter X) :
    (strongDoubleShrinkFilter F).sets ⊆ F.sets :=
  fun _ ⟨_, hWF, _, hWV, hVU⟩ ↦ mem_of_superset hWF (hWV.subset.trans hVU.subset)

end WeaklyCauchyFilterSection

/-- For every point `x` in a cover space `X`, `coverNhdsFilter x` is a weakly Cauchy filter. -/
theorem isWeaklyCauchyFilter_coverNhdsFilter {X : Type u} [CoverSpace X] (x : X) :
    IsWeaklyCauchyFilter (coverNhdsFilter x) :=
  (isCauchyFilter_coverNhdsFilter x).isWeaklyCauchyFilter

section StronglyCauchyMap
variable {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]

/-- A map `f : X → Y` between precover spaces is a strongly Cauchy map if pushing forward along
`f` preserves weakly Cauchy filters. -/
def IsStronglyCauchyMap (f : X → Y) : Prop :=
  ∀ ⦃F : Filter X⦄, IsWeaklyCauchyFilter F → IsWeaklyCauchyFilter (Filter.map f F)
/-- Definitional equality for `IsStronglyCauchyMap`. -/
theorem isStronglyCauchyMap_def (f : X → Y) : IsStronglyCauchyMap f =
    (∀ ⦃F : Filter X⦄, IsWeaklyCauchyFilter F → IsWeaklyCauchyFilter (Filter.map f F)) := rfl
/-- Unfolding equivalence for `IsStronglyCauchyMap`. -/
theorem isStronglyCauchyMap_iff {f : X → Y} : IsStronglyCauchyMap f ↔
    ∀ F : Filter X, IsWeaklyCauchyFilter F → IsWeaklyCauchyFilter (Filter.map f F) := Iff.rfl
/-- Every cover map is constructively a strongly Cauchy map. -/
theorem IsCoverMap.isStronglyCauchyMap {f : X → Y} (hf : IsCoverMap f) :
    IsStronglyCauchyMap f := fun _ hF ↦
  ⟨hF.isWeaklyProperFilter.map f, fun _ hD ↦
    let ⟨_, ⟨V, hVD, rfl⟩, hUF⟩ := hF.exists_mem_of_isCauchyCover (hf hD)
    ⟨V, hVD, mem_map.mpr hUF⟩⟩
/-- Every strongly Cauchy map is constructively a Cauchy map. -/
theorem IsStronglyCauchyMap.isCauchyMap {f : X → Y} (hf : IsStronglyCauchyMap f) :
    IsCauchyMap f := fun _ hF ↦ ⟨hF.isProperFilter.map f, (hf hF.isWeaklyCauchyFilter).2⟩
/-- Strongly Cauchy maps preserve equivalence of weakly Cauchy filters. -/
theorem IsStronglyCauchyMap.cauchyFilterEquiv {f : X → Y} (hf : IsStronglyCauchyMap f)
    {F G : Filter X} (hF : IsWeaklyCauchyFilter F) (hFG : CauchyFilterEquiv F G) :
    CauchyFilterEquiv (Filter.map f F) (Filter.map f G) := by
  have hsup : IsWeaklyCauchyFilter (Filter.map f (F ⊔ G)) :=
    hf ((cauchyFilterEquiv_iff_isWeaklyCauchyFilter_sup hF).mp hFG)
  rw [Filter.map_sup] at hsup
  exact hsup.satisfiesCauchyCondition

end StronglyCauchyMap

/-- The identity map on any precover space is a strongly Cauchy map. -/
@[simp] theorem isStronglyCauchyMap_id (X : Type u) [PrecoverSpace X] :
    IsStronglyCauchyMap (id : X → X) := fun _ hF ↦ by rwa [Filter.map_id]
/-- Namespace alias for `isStronglyCauchyMap_id`. -/
theorem IsStronglyCauchyMap.id (X : Type u) [PrecoverSpace X] :
    IsStronglyCauchyMap (fun x : X ↦ x) := isStronglyCauchyMap_id X
/-- Strongly Cauchy maps are closed under composition. -/
theorem IsStronglyCauchyMap.comp {X : Type u} {Y : Type v} {Z : Type w}
    [PrecoverSpace X] [PrecoverSpace Y] [PrecoverSpace Z]
    {g : Y → Z} {f : X → Y} (hg : IsStronglyCauchyMap g) (hf : IsStronglyCauchyMap f) :
    IsStronglyCauchyMap (g ∘ f) := fun _ hF ↦ by rw [← Filter.map_map]; exact hg (hf hF)
/-- Every strongly Cauchy map between cover spaces is continuous for the induced topologies. -/
theorem IsStronglyCauchyMap.continuous {X : Type u} {Y : Type v} [CoverSpace X] [CoverSpace Y]
    {f : X → Y} (hf : IsStronglyCauchyMap f) :
    @Continuous X Y (CoverSpace.toTopologicalSpace X) (CoverSpace.toTopologicalSpace Y) f :=
  hf.isCauchyMap.continuous
/-- `CoverTop` form of `IsStronglyCauchyMap.continuous`. -/
theorem IsStronglyCauchyMap.continuous_coverTop {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] {f : CoverTop X → CoverTop Y} (hf : IsStronglyCauchyMap f) :
    Continuous f := hf.isCauchyMap.continuous_coverTop

/-- Bundled weakly Cauchy filter on a precover space `X`. -/
@[ext] structure WeaklyCauchyFilter (X : Type u) [PrecoverSpace X] where
  /-- The underlying filter on `X`. -/
  toFilter : Filter X
  /-- Proof that `toFilter` is a weakly Cauchy filter. -/
  isWeaklyCauchyFilter' : IsWeaklyCauchyFilter toFilter

instance (X : Type u) [PrecoverSpace X] : SetLike (WeaklyCauchyFilter X) (Set X) where
  coe F := F.toFilter.sets
  coe_injective _ _ h := WeaklyCauchyFilter.ext (Filter.sets_injective h)
/-- Membership in `F.toFilter` coincides with `SetLike` membership in `F`. -/
@[simp] theorem WeaklyCauchyFilter.mem_toFilter_iff {X : Type u} [PrecoverSpace X]
    {F : WeaklyCauchyFilter X} {U : Set X} : U ∈ F.toFilter ↔ U ∈ F := Iff.rfl
/-- Every bundled `WeaklyCauchyFilter` satisfies `IsWeaklyCauchyFilter`. -/
theorem WeaklyCauchyFilter.isWeaklyCauchyFilter {X : Type u} [PrecoverSpace X]
    (F : WeaklyCauchyFilter X) : IsWeaklyCauchyFilter F.toFilter := F.isWeaklyCauchyFilter'
/-- Every bundled `WeaklyCauchyFilter` is weakly proper. -/
theorem WeaklyCauchyFilter.isWeaklyProperFilter {X : Type u} [PrecoverSpace X]
    (F : WeaklyCauchyFilter X) : IsWeaklyProperFilter F.toFilter :=
  F.isWeaklyCauchyFilter'.isWeaklyProperFilter
/-- Push forward a bundled `WeaklyCauchyFilter` along a strongly Cauchy map. -/
def WeaklyCauchyFilter.map {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {f : X → Y} (hf : IsStronglyCauchyMap f) (F : WeaklyCauchyFilter X) : WeaklyCauchyFilter Y :=
  ⟨Filter.map f F.toFilter, hf F.isWeaklyCauchyFilter⟩

/-- Bundled strongly regular weakly Cauchy filter on a precover space `X`. -/
@[ext] structure StronglyRegularWeaklyCauchyFilter (X : Type u) [PrecoverSpace X] where
  /-- The underlying filter on `X`. -/
  toFilter : Filter X
  /-- Proof that `toFilter` is a strongly regular weakly Cauchy filter. -/
  isStronglyRegularWeaklyCauchyFilter' : IsStronglyRegularWeaklyCauchyFilter toFilter

instance (X : Type u) [PrecoverSpace X] :
    SetLike (StronglyRegularWeaklyCauchyFilter X) (Set X) where
  coe F := F.toFilter.sets
  coe_injective _ _ h := StronglyRegularWeaklyCauchyFilter.ext (Filter.sets_injective h)
/-- Membership in `F.toFilter` coincides with `SetLike` membership in `F`. -/
@[simp] theorem StronglyRegularWeaklyCauchyFilter.mem_toFilter_iff {X : Type u} [PrecoverSpace X]
    {F : StronglyRegularWeaklyCauchyFilter X} {U : Set X} : U ∈ F.toFilter ↔ U ∈ F := Iff.rfl
/-- Every bundled `StronglyRegularWeaklyCauchyFilter` satisfies
`IsStronglyRegularWeaklyCauchyFilter`. -/
theorem StronglyRegularWeaklyCauchyFilter.isStronglyRegularWeaklyCauchyFilter {X : Type u}
    [PrecoverSpace X] (F : StronglyRegularWeaklyCauchyFilter X) :
    IsStronglyRegularWeaklyCauchyFilter F.toFilter := F.isStronglyRegularWeaklyCauchyFilter'
/-- Every bundled `StronglyRegularWeaklyCauchyFilter` satisfies `IsWeaklyCauchyFilter`. -/
theorem StronglyRegularWeaklyCauchyFilter.isWeaklyCauchyFilter {X : Type u} [PrecoverSpace X]
    (F : StronglyRegularWeaklyCauchyFilter X) : IsWeaklyCauchyFilter F.toFilter :=
  F.isStronglyRegularWeaklyCauchyFilter'.isWeaklyCauchyFilter
/-- Underlying bundled `WeaklyCauchyFilter` of a `StronglyRegularWeaklyCauchyFilter`. -/
def StronglyRegularWeaklyCauchyFilter.toWeaklyCauchyFilter {X : Type u} [PrecoverSpace X]
    (F : StronglyRegularWeaklyCauchyFilter X) : WeaklyCauchyFilter X :=
  ⟨F.toFilter, F.isWeaklyCauchyFilter⟩

section StronglyRegularRepresentatives
variable {X : Type u} [CoverSpace X] [IsStronglyRegularCover X]

/-- Constructive transitivity of `CauchyFilterEquiv` in a strongly regular cover space `X`
through any weakly proper middle filter `G`. -/
theorem CauchyFilterEquiv.trans_of_isWeaklyProperFilter {F G H : Filter X}
    (hFG : CauchyFilterEquiv F G) (hG : IsWeaklyProperFilter G) (hGH : CauchyFilterEquiv G H) :
    CauchyFilterEquiv F H := by
  intro C hC; obtain ⟨V, ⟨U, hUC, hVU⟩, hVF, hVG⟩ := hFG hC.stronglyRatherBelow
  exact ⟨U, hUC, mem_of_superset hVF hVU.subset, hGH.mem_of_coverStronglyRatherBelow hG hVU hVG⟩

/-- For every point `x` in a strongly regular cover space `X`, `coverNhdsFilter x` is a strongly
regular weakly Cauchy filter. -/
theorem isStronglyRegularWeaklyCauchyFilter_coverNhdsFilter (x : X) :
    IsStronglyRegularWeaklyCauchyFilter (coverNhdsFilter x) :=
  ⟨isWeaklyCauchyFilter_coverNhdsFilter x, fun _ hU ↦ hU.exists_coverStronglyRatherBelow⟩

/-- In a strongly regular cover space, `strongRegularizeWeaklyCauchyFilter F` is weakly Cauchy
whenever `F` is weakly Cauchy. -/
theorem isWeaklyCauchyFilter_strongRegularizeWeaklyCauchyFilter {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) :
    IsWeaklyCauchyFilter (strongRegularizeWeaklyCauchyFilter F) := by
  refine ⟨hF.isWeaklyProperFilter.mono_sets (strongRegularizeWeaklyCauchyFilter_sets_subset hF),
    fun C hC ↦ ?_⟩
  obtain ⟨V, ⟨U, hUC, hVU⟩, hVF⟩ := hF.exists_mem_of_isCauchyCover hC.stronglyRatherBelow
  exact ⟨U, hUC, fun G hG hGF ↦
    (cauchyFilterEquiv_of_sets_subset_right_of_isWeaklyCauchyFilter hG hGF)
      |>.mem_of_coverStronglyRatherBelow hF.isWeaklyProperFilter hVU hVF⟩

/-- In a strongly regular cover space, `strongRegularizeWeaklyCauchyFilter F` is equivalent to
`F` whenever `F` is weakly Cauchy. -/
theorem cauchyFilterEquiv_strongRegularizeWeaklyCauchyFilter {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) :
    CauchyFilterEquiv (strongRegularizeWeaklyCauchyFilter F) F :=
  cauchyFilterEquiv_of_sets_subset_left_of_isWeaklyCauchyFilter
    (isWeaklyCauchyFilter_strongRegularizeWeaklyCauchyFilter hF)
    (strongRegularizeWeaklyCauchyFilter_sets_subset hF)

private theorem isWeaklyCauchyFilter_strongDoubleShrinkFilter {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) : IsWeaklyCauchyFilter (strongDoubleShrinkFilter F) :=
  ⟨hF.isWeaklyProperFilter.mono_sets (strongDoubleShrinkFilter_sets_subset F), fun _ hC ↦
    let ⟨W, ⟨V, ⟨U, hUC, hVU⟩, hWV⟩, hWF⟩ :=
      hF.exists_mem_of_isCauchyCover hC.stronglyRatherBelow.stronglyRatherBelow
    ⟨U, hUC, W, hWF, V, hWV, hVU⟩⟩

/-- In a strongly regular cover space, `strongRegularizeWeaklyCauchyFilter F` is a strongly
regular weakly Cauchy filter whenever `F` is weakly Cauchy. -/
theorem isStronglyRegularWeaklyCauchyFilter_strongRegularizeWeaklyCauchyFilter {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) :
    IsStronglyRegularWeaklyCauchyFilter (strongRegularizeWeaklyCauchyFilter F) := by
  refine ⟨isWeaklyCauchyFilter_strongRegularizeWeaklyCauchyFilter hF, fun U hUM ↦ ?_⟩
  obtain ⟨W, hWF, V, hWV, hVU⟩ :=
    hUM (strongDoubleShrinkFilter F) (isWeaklyCauchyFilter_strongDoubleShrinkFilter hF)
      (strongDoubleShrinkFilter_sets_subset F)
  exact ⟨V, (cauchyFilterEquiv_strongRegularizeWeaklyCauchyFilter hF).symm
    |>.mem_of_coverStronglyRatherBelow hF.isWeaklyProperFilter hWV hWF, hVU⟩

/-- Explicit membership formula for `strongRegularizeWeaklyCauchyFilter F`:
`U ∈ strongRegularizeWeaklyCauchyFilter F ↔ ∃ V ∈ F, CoverStronglyRatherBelow V U`. -/
theorem mem_strongRegularizeWeaklyCauchyFilter_iff_exists_coverStronglyRatherBelow {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) {U : Set X} :
    U ∈ strongRegularizeWeaklyCauchyFilter F ↔ ∃ V ∈ F, CoverStronglyRatherBelow V U :=
  ⟨fun hU ↦ let ⟨V, hVM, hVU⟩ :=
      (isStronglyRegularWeaklyCauchyFilter_strongRegularizeWeaklyCauchyFilter
        hF).exists_coverStronglyRatherBelow hU
    ⟨V, strongRegularizeWeaklyCauchyFilter_sets_subset hF hVM, hVU⟩,
    fun ⟨_, hVF, hVU⟩ ↦ (cauchyFilterEquiv_strongRegularizeWeaklyCauchyFilter hF).symm
      |>.mem_of_coverStronglyRatherBelow hF.isWeaklyProperFilter hVU hVF⟩

/-- `strongRegularizeWeaklyCauchyFilter F` is the unique strongly regular weakly Cauchy filter
equivalent to `F`. -/
theorem eq_strongRegularizeWeaklyCauchyFilter_of_isStronglyRegularWeaklyCauchyFilter
    {F G : Filter X} (hF : IsWeaklyCauchyFilter F) (hG : IsStronglyRegularWeaklyCauchyFilter G)
    (hGF : CauchyFilterEquiv G F) : G = strongRegularizeWeaklyCauchyFilter F :=
  hG.eq_of_cauchyFilterEquiv
    (isStronglyRegularWeaklyCauchyFilter_strongRegularizeWeaklyCauchyFilter hF)
    (hGF.trans_of_isWeaklyProperFilter hF.isWeaklyProperFilter
      (cauchyFilterEquiv_strongRegularizeWeaklyCauchyFilter hF).symm)

/-- Existence and uniqueness of a strongly regular weakly Cauchy filter equivalent to any weakly
Cauchy filter `F` in a strongly regular cover space `X`. -/
theorem existsUnique_stronglyRegularWeaklyCauchyFilter_equiv {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) :
    ∃! G : Filter X, IsStronglyRegularWeaklyCauchyFilter G ∧ CauchyFilterEquiv G F :=
  ⟨strongRegularizeWeaklyCauchyFilter F,
    ⟨isStronglyRegularWeaklyCauchyFilter_strongRegularizeWeaklyCauchyFilter hF,
      cauchyFilterEquiv_strongRegularizeWeaklyCauchyFilter hF⟩,
    fun _ ⟨hG, hGF⟩ ↦
      eq_strongRegularizeWeaklyCauchyFilter_of_isStronglyRegularWeaklyCauchyFilter hF hG hGF⟩

/-- Strongly regularizing an already strongly regular weakly Cauchy filter leaves it unchanged. -/
theorem IsStronglyRegularWeaklyCauchyFilter.strongRegularizeWeaklyCauchyFilter_eq {F : Filter X}
    (hF : IsStronglyRegularWeaklyCauchyFilter F) : strongRegularizeWeaklyCauchyFilter F = F :=
  (eq_strongRegularizeWeaklyCauchyFilter_of_isStronglyRegularWeaklyCauchyFilter
    hF.isWeaklyCauchyFilter hF hF.isWeaklyCauchyFilter.cauchyFilterEquiv_refl).symm

/-- Bundled strongly regular weakly Cauchy neighborhood filter associated to a point `x`. -/
def StronglyRegularWeaklyCauchyFilter.ofPoint (x : X) : StronglyRegularWeaklyCauchyFilter X :=
  ⟨coverNhdsFilter x, isStronglyRegularWeaklyCauchyFilter_coverNhdsFilter x⟩
/-- Underlying filter of `StronglyRegularWeaklyCauchyFilter.ofPoint`. -/
@[simp] theorem StronglyRegularWeaklyCauchyFilter.toFilter_ofPoint (x : X) :
    (StronglyRegularWeaklyCauchyFilter.ofPoint x).toFilter = coverNhdsFilter x := rfl
/-- Membership in `StronglyRegularWeaklyCauchyFilter.ofPoint x` is equivalent to
`IsCoverNhds x`. -/
@[simp] theorem StronglyRegularWeaklyCauchyFilter.mem_ofPoint_iff {x : X} {U : Set X} :
    U ∈ StronglyRegularWeaklyCauchyFilter.ofPoint x ↔ IsCoverNhds x U := Iff.rfl
/-- Canonical strong regularization sending any bundled `WeaklyCauchyFilter X` to its unique
equivalent `StronglyRegularWeaklyCauchyFilter X`. -/
def WeaklyCauchyFilter.strongRegularize (F : WeaklyCauchyFilter X) :
    StronglyRegularWeaklyCauchyFilter X :=
  ⟨strongRegularizeWeaklyCauchyFilter F.toFilter,
    isStronglyRegularWeaklyCauchyFilter_strongRegularizeWeaklyCauchyFilter F.isWeaklyCauchyFilter⟩
/-- Underlying filter of `WeaklyCauchyFilter.strongRegularize`. -/
@[simp] theorem WeaklyCauchyFilter.toFilter_strongRegularize (F : WeaklyCauchyFilter X) :
    F.strongRegularize.toFilter = strongRegularizeWeaklyCauchyFilter F.toFilter := rfl

end StronglyRegularRepresentatives

/-- Equivalence of weakly Cauchy filters forms a `Setoid` on `WeaklyCauchyFilter X` in any
strongly regular cover space `X`. -/
instance WeaklyCauchyFilter.instSetoid (X : Type u) [CoverSpace X] [IsStronglyRegularCover X] :
    Setoid (WeaklyCauchyFilter X) where
  r F G := CauchyFilterEquiv F.toFilter G.toFilter
  iseqv :=
    { refl := fun F ↦ F.isWeaklyCauchyFilter.cauchyFilterEquiv_refl
      symm := fun h ↦ h.symm
      trans := fun {_ G _} hFG hGH ↦
        hFG.trans_of_isWeaklyProperFilter G.isWeaklyProperFilter hGH }
/-- Unfolding characterization of `≈` on `WeaklyCauchyFilter X`. -/
theorem WeaklyCauchyFilter.equiv_iff {X : Type u} [CoverSpace X] [IsStronglyRegularCover X]
    {F G : WeaklyCauchyFilter X} : F ≈ G ↔ CauchyFilterEquiv F.toFilter G.toFilter := Iff.rfl

/-- Bijection between equivalence classes of weakly Cauchy filters and bundled strongly regular
weakly Cauchy filters in a strongly regular cover space `X`. -/
def WeaklyCauchyFilter.quotientEquivStronglyRegularWeaklyCauchyFilter (X : Type u)
    [CoverSpace X] [IsStronglyRegularCover X] :
    Quotient (WeaklyCauchyFilter.instSetoid X) ≃ StronglyRegularWeaklyCauchyFilter X where
  toFun := Quotient.lift WeaklyCauchyFilter.strongRegularize fun F G hFG ↦
    StronglyRegularWeaklyCauchyFilter.ext <|
      eq_strongRegularizeWeaklyCauchyFilter_of_isStronglyRegularWeaklyCauchyFilter
        G.isWeaklyCauchyFilter F.strongRegularize.isStronglyRegularWeaklyCauchyFilter
        ((cauchyFilterEquiv_strongRegularizeWeaklyCauchyFilter F.isWeaklyCauchyFilter)
          |>.trans_of_isWeaklyProperFilter F.isWeaklyProperFilter hFG)
  invFun R := Quotient.mk _ R.toWeaklyCauchyFilter
  left_inv := Quotient.ind fun F ↦ Quotient.sound <|
    cauchyFilterEquiv_strongRegularizeWeaklyCauchyFilter F.isWeaklyCauchyFilter
  right_inv R := StronglyRegularWeaklyCauchyFilter.ext
    R.isStronglyRegularWeaklyCauchyFilter.strongRegularizeWeaklyCauchyFilter_eq

/-! ### Proper precover spaces and strongly regular / strongly proper bases
(Section 7 line 1568 and Section 8 lines 1895–1925) -/

/-- A precover space `X` is proper if `C` is a Cauchy cover whenever `C ∪ {∅}` is a Cauchy
cover. -/
class IsProperPrecover (X : Type u) [PrecoverSpace X] : Prop where
  /-- Removing `{∅}` from a Cauchy cover preserves the Cauchy cover property. -/
  isCauchyCover_of_union_singleton_empty :
    ∀ ⦃C : Set (Set X)⦄, IsCauchyCover (C ∪ {∅}) → IsCauchyCover C
/-- Unfolding characterization of `IsProperPrecover`. -/
theorem isProperPrecover_iff {X : Type u} [PrecoverSpace X] :
    IsProperPrecover X ↔ ∀ C : Set (Set X), IsCauchyCover (C ∪ {∅}) → IsCauchyCover C :=
  ⟨fun h ↦ h.isCauchyCover_of_union_singleton_empty, fun h ↦ ⟨h⟩⟩
/-- In a proper precover space, `IsCauchyCover (C ∪ {∅})` implies `IsCauchyCover C`. -/
theorem IsCauchyCover.of_union_singleton_empty {X : Type u} [PrecoverSpace X]
    [IsProperPrecover X] {C : Set (Set X)} (hC : IsCauchyCover (C ∪ {∅})) : IsCauchyCover C :=
  IsProperPrecover.isCauchyCover_of_union_singleton_empty hC
/-- `insert ∅ C` form of `IsCauchyCover.of_union_singleton_empty`. -/
theorem IsCauchyCover.of_insert_empty {X : Type u} [PrecoverSpace X] [IsProperPrecover X]
    {C : Set (Set X)} (hC : IsCauchyCover (insert ∅ C)) : IsCauchyCover C :=
  (union_singleton (s := C) (a := (∅ : Set X)) ▸ hC).of_union_singleton_empty

instance (X : Type u) [Nonempty X] [PrecoverSpace X] : IsProperPrecover X where
  isCauchyCover_of_union_singleton_empty C hC := by
    obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨U₀, hU₀, hx₀⟩ := hC.exists_mem x₀
    have hU₀C : U₀ ∈ C := hU₀.elim id fun hU₀e ↦
      False.elim (by rw [mem_singleton_iff.mp hU₀e] at hx₀; exact hx₀)
    exact hC.of_refines fun U hU ↦ hU.elim (fun hUC ↦ ⟨U, hUC, Subset.rfl⟩)
      fun hUe ↦ ⟨U₀, hU₀C, mem_singleton_iff.mp hUe ▸ empty_subset U₀⟩

section PrecoverBase
variable {X : Type u}

/-- Given a `PrecoverBase` `B` on `X`, `V` is strongly `B`-rather-below `U` if `{Vᶜ, U} ∈ B`. -/
def PrecoverBase.StronglyRatherBelow (B : PrecoverBase X) (V U : Set X) : Prop :=
  ({Vᶜ, U} : Set (Set X)) ∈ B
/-- Definitional equality for `PrecoverBase.StronglyRatherBelow`. -/
theorem PrecoverBase.stronglyRatherBelow_def (B : PrecoverBase X) (V U : Set X) :
    B.StronglyRatherBelow V U = (({Vᶜ, U} : Set (Set X)) ∈ B) := rfl
/-- Unfolding equivalence for `PrecoverBase.StronglyRatherBelow`. -/
@[grind =] theorem PrecoverBase.stronglyRatherBelow_iff {B : PrecoverBase X} {V U : Set X} :
    B.StronglyRatherBelow V U ↔ ({Vᶜ, U} : Set (Set X)) ∈ B := Iff.rfl
/-- Every strongly `B`-rather-below pair is `B`-rather-below. -/
theorem PrecoverBase.StronglyRatherBelow.ratherBelow {B : PrecoverBase X} {V U : Set X}
    (h : B.StronglyRatherBelow V U) : B.RatherBelow V U := by
  refine B.mem_of_refines h fun W hW ↦ ⟨W, ?_, Subset.rfl⟩; rcases hW with hWc | hWU
  · rw [hWc]; exact fun ⟨_, hxc, hxV⟩ ↦ False.elim (hxc hxV)
  · rw [mem_singleton_iff.mp hWU]; exact fun _ ↦ Subset.rfl
/-- If `V` is strongly `B`-rather-below `U`, then `V ⊆ U`. -/
theorem PrecoverBase.StronglyRatherBelow.subset {B : PrecoverBase X} {V U : Set X}
    (h : B.StronglyRatherBelow V U) : V ⊆ U := fun x hxV ↦ by
  obtain ⟨W, hW, hxW⟩ := mem_sUnion_of_isSetCover (B.isSetCover_of_mem h) x
  rcases hW with hWc | hWU
  · rw [hWc] at hxW; exact False.elim (hxW hxV)
  · rwa [mem_singleton_iff.mp hWU] at hxW
/-- Monotonicity of `PrecoverBase.StronglyRatherBelow` in both arguments. -/
theorem PrecoverBase.StronglyRatherBelow.mono {B : PrecoverBase X} {V' V U U' : Set X}
    (hV : V' ⊆ V) (h : B.StronglyRatherBelow V U) (hU : U ⊆ U') :
    B.StronglyRatherBelow V' U' := by
  refine B.mem_of_refines h fun W hW ↦ ?_; rcases hW with hWc | hWU
  · exact ⟨V'ᶜ, Or.inl rfl, hWc ▸ compl_subset_compl.mpr hV⟩
  · exact ⟨U', Or.inr rfl, (mem_singleton_iff.mp hWU).le.trans hU⟩
/-- `PrecoverBase.StronglyRatherBelow` is closed under pairwise intersections. -/
theorem PrecoverBase.StronglyRatherBelow.inter {B : PrecoverBase X} {V V' U U' : Set X}
    (h : B.StronglyRatherBelow V U) (h' : B.StronglyRatherBelow V' U') :
    B.StronglyRatherBelow (V ∩ V') (U ∩ U') := by
  refine B.mem_of_refines (B.inter_mem_of_mem h h') ?_; rintro _ ⟨W₁, hW₁, W₂, hW₂, rfl⟩
  rcases hW₁ with hW₁c | hW₁U
  · rw [hW₁c]; exact ⟨(V ∩ V')ᶜ, Or.inl rfl, fun _ hx hVV' ↦ hx.1 hVV'.1⟩
  · rw [mem_singleton_iff.mp hW₁U]; rcases hW₂ with hW₂c | hW₂U'
    · rw [hW₂c]; exact ⟨(V ∩ V')ᶜ, Or.inl rfl, fun _ hx hVV' ↦ hx.2 hVV'.2⟩
    · rw [mem_singleton_iff.mp hW₂U']; exact ⟨U ∩ U', Or.inr rfl, Subset.rfl⟩
/-- Every subset is strongly `B`-rather-below `Set.univ`. -/
@[simp] theorem PrecoverBase.StronglyRatherBelow.univ_right (B : PrecoverBase X) (V : Set X) :
    B.StronglyRatherBelow V Set.univ :=
  B.mem_of_refines B.univ_singleton_mem fun _ hW ↦
    ⟨Set.univ, Or.inr rfl, (mem_singleton_iff.mp hW).le⟩
/-- The empty set is strongly `B`-rather-below every subset. -/
@[simp] theorem PrecoverBase.StronglyRatherBelow.empty_left (B : PrecoverBase X) (U : Set X) :
    B.StronglyRatherBelow ∅ U :=
  B.mem_of_refines B.univ_singleton_mem fun _ hW ↦
    ⟨∅ᶜ, Or.inl rfl, (mem_singleton_iff.mp hW).le.trans compl_empty.symm.subset⟩
/-- Every strongly `B`-rather-below pair is cover-strongly-rather-below in
`PrecoverSpace.ofSubbase B B.isPrecoverSubbase`. -/
theorem PrecoverBase.StronglyRatherBelow.coverStronglyRatherBelow {B : PrecoverBase X}
    {V U : Set X} (h : B.StronglyRatherBelow V U) :
    @CoverStronglyRatherBelow X (PrecoverSpace.ofSubbase B B.isPrecoverSubbase) V U :=
  PrecoverClosure.of_mem h
/-- If `B` generates the Cauchy covers of `X`, then `B.StronglyRatherBelow V U` implies
`CoverStronglyRatherBelow V U`. -/
theorem PrecoverBase.StronglyRatherBelow.coverStronglyRatherBelow_of_eq_precoverClosure
    [PrecoverSpace X] {B : PrecoverBase X}
    (hB : PrecoverSpace.cauchyCovers (X := X) = precoverClosure (B : Set (Set (Set X))))
    {V U : Set X} (h : B.StronglyRatherBelow V U) : CoverStronglyRatherBelow V U := by
  rw [coverStronglyRatherBelow_iff, ← mem_cauchyCovers_iff, hB]; exact subset_precoverClosure _ h

/-- A `PrecoverBase` `B` is strongly regular if for every `C ∈ B`, the strongly
`B`-rather-below shrinkings of `C` belong to `precoverClosure B`. -/
def PrecoverBase.IsStronglyRegular (B : PrecoverBase X) : Prop :=
  ∀ ⦃C : Set (Set X)⦄, C ∈ B →
    {V : Set X | ∃ U ∈ C, B.StronglyRatherBelow V U} ∈ precoverClosure (B : Set (Set (Set X)))
/-- Definitional equality for `PrecoverBase.IsStronglyRegular`. -/
theorem PrecoverBase.isStronglyRegular_def (B : PrecoverBase X) :
    B.IsStronglyRegular = (∀ ⦃C : Set (Set X)⦄, C ∈ B →
      {V : Set X | ∃ U ∈ C, B.StronglyRatherBelow V U} ∈
        precoverClosure (B : Set (Set (Set X)))) := rfl
/-- Unfolding equivalence for `PrecoverBase.IsStronglyRegular`. -/
theorem PrecoverBase.isStronglyRegular_iff {B : PrecoverBase X} :
    B.IsStronglyRegular ↔ ∀ C ∈ B,
      {V : Set X | ∃ U ∈ C, B.StronglyRatherBelow V U} ∈
        precoverClosure (B : Set (Set (Set X))) := Iff.rfl
/-- Every strongly regular `PrecoverBase` is regular. -/
theorem PrecoverBase.IsStronglyRegular.isRegular {B : PrecoverBase X}
    (hB : B.IsStronglyRegular) : B.IsRegular := fun _ hC ↦
  PrecoverClosure.of_refines (hB hC) fun V ⟨U, hUC, hVU⟩ ↦
    ⟨V, ⟨U, hUC, hVU.ratherBelow⟩, Subset.rfl⟩
/-- Extension of strong `B`-regularity from `B` to all covers in `precoverClosure B`. -/
theorem PrecoverBase.IsStronglyRegular.stronglyRatherBelow_mem_precoverClosure
    {B : PrecoverBase X} (hB : B.IsStronglyRegular) {C : Set (Set X)}
    (hC : C ∈ precoverClosure (B : Set (Set (Set X)))) :
    {V : Set X | ∃ U ∈ C, B.StronglyRatherBelow V U} ∈ precoverClosure (B : Set (Set (Set X))) :=
  precoverClosure_regular_of_subbase (PrecoverBase.StronglyRatherBelow.univ_right B Set.univ)
    (fun _ _ _ hWV hVU ↦ hWV.mono Subset.rfl hVU)
    (fun _ _ _ _ ↦ PrecoverBase.StronglyRatherBelow.inter) (fun _ hCB ↦ hB hCB) C hC
/-- Any cover space `X` admitting a strongly regular base `B` is strongly regular. -/
theorem isStronglyRegularCover_of_precoverBase [CoverSpace X] {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure (B : Set (Set (Set X))))
    (hB : B.IsStronglyRegular) : IsStronglyRegularCover X where
  stronglyRatherBelow_mem C hC := by
    have hC' : C ∈ precoverClosure (B : Set (Set (Set X))) := by
      rwa [← hB_eq, mem_cauchyCovers_iff]
    have hshr :
        {V : Set X | ∃ U ∈ C, B.StronglyRatherBelow V U} ∈ PrecoverSpace.cauchyCovers (X := X) :=
      hB_eq ▸ hB.stronglyRatherBelow_mem_precoverClosure hC'
    exact IsCauchyCover.mono hshr fun _ ⟨U, hUC, hVU⟩ ↦
      ⟨U, hUC, hVU.coverStronglyRatherBelow_of_eq_precoverClosure hB_eq⟩

/-- Every strongly regular `UniformCoverStructure` yields a strongly regular `PrecoverBase`. -/
theorem UniformCoverStructure.IsStronglyRegular.isStronglyRegular_toPrecoverBase
    {U : UniformCoverStructure X} (hU : U.IsStronglyRegular) :
    U.toPrecoverBase.IsStronglyRegular := by
  intro C hC; obtain ⟨D, hDU, hstar⟩ := hU hC
  refine PrecoverClosure.of_refines (PrecoverClosure.of_mem hDU) fun V hVD ↦ ?_
  obtain ⟨U', hU'C, hVU'⟩ := hstar V hVD
  refine ⟨V, ⟨U', hU'C, U.mem_of_refines hDU fun W hWD ↦ ?_⟩, Subset.rfl⟩
  exact (hVU' W hWD).elim
    (fun hdisj ↦ ⟨Vᶜ, Or.inl rfl, fun x hxW hxV ↦ hdisj ⟨x, hxW, hxV⟩⟩)
    (fun hsub ↦ ⟨U', Or.inr rfl, hsub⟩)

/-- A `PrecoverBase` `B` is strongly proper if restricting any basic cover `C ∈ B` to its
nonempty members yields a basic cover in `B`. -/
def PrecoverBase.IsStronglyProper (B : PrecoverBase X) : Prop :=
  ∀ ⦃C : Set (Set X)⦄, C ∈ B → {U ∈ C | U.Nonempty} ∈ B
/-- Definitional equality for `PrecoverBase.IsStronglyProper`. -/
theorem PrecoverBase.isStronglyProper_def (B : PrecoverBase X) :
    B.IsStronglyProper = (∀ ⦃C : Set (Set X)⦄, C ∈ B → {U ∈ C | U.Nonempty} ∈ B) := rfl
/-- Unfolding equivalence for `PrecoverBase.IsStronglyProper`. -/
theorem PrecoverBase.isStronglyProper_iff {B : PrecoverBase X} :
    B.IsStronglyProper ↔ ∀ C ∈ B, {U ∈ C | U.Nonempty} ∈ B := Iff.rfl
/-- Constructively, if `(CoverSpace.toPrecoverBase X).IsStronglyProper`, then `X` is a proper
precover space. -/
theorem CoverSpace.isProperPrecover_of_isStronglyProper_toPrecoverBase [CoverSpace X]
    (h : (CoverSpace.toPrecoverBase X).IsStronglyProper) : IsProperPrecover X where
  isCauchyCover_of_union_singleton_empty _ hC :=
    IsCauchyCover.mono (h hC) fun _ ⟨hUe, hUne⟩ ↦
      hUe.elim id fun he ↦ False.elim (not_nonempty_empty (mem_singleton_iff.mp he ▸ hUne))

end PrecoverBase

/-- `(CoverSpace.toPrecoverBase X).IsStronglyRegular` holds iff `IsStronglyRegularCover X`. -/
theorem CoverSpace.isStronglyRegular_toPrecoverBase_iff (X : Type u) [CoverSpace X] :
    (CoverSpace.toPrecoverBase X).IsStronglyRegular ↔ IsStronglyRegularCover X := by
  rw [PrecoverBase.isStronglyRegular_iff, isStronglyRegularCover_iff,
    CoverSpace.precoverClosure_toPrecoverBase X]; rfl

/-- The `PrecoverBase` of uniform covers of any (pseudo)metric space is strongly regular. -/
theorem UniformCoverStructure.isStronglyRegular_toPrecoverBase_ofPseudoMetricSpace (X : Type u)
    [PseudoMetricSpace X] :
    ((UniformCoverStructure.ofPseudoMetricSpace X).toPrecoverBase).IsStronglyRegular :=
  (UniformCoverStructure.isStronglyRegular_ofPseudoMetricSpace X).isStronglyRegular_toPrecoverBase

/-- Classical equivalence between `(CoverSpace.toPrecoverBase X).IsStronglyProper` and
`IsProperPrecover X`. -/
theorem CoverSpace.isStronglyProper_toPrecoverBase_iff_isProperPrecover (X : Type u)
    [CoverSpace X] :
    (CoverSpace.toPrecoverBase X).IsStronglyProper ↔ IsProperPrecover X := by
  refine ⟨CoverSpace.isProperPrecover_of_isStronglyProper_toPrecoverBase, fun h C hC ↦ ?_⟩
  refine h.isCauchyCover_of_union_singleton_empty (IsCauchyCover.of_refines hC fun U hUC ↦ ?_)
  exact (Classical.em U.Nonempty).elim (fun hUne ↦ ⟨U, Or.inl ⟨hUC, hUne⟩, Subset.rfl⟩)
    fun hUne ↦ ⟨∅, Or.inr rfl, (not_nonempty_iff_eq_empty.mp hUne).subset⟩

/-- Constructively, the uniform covers of any `UniformSpace` form a strongly proper base. -/
theorem UniformCoverStructure.isStronglyProper_toPrecoverBase_ofUniformSpace (X : Type u)
    [UniformSpace X] :
    ((UniformCoverStructure.ofUniformSpace X).toPrecoverBase).IsStronglyProper := by
  rintro C ⟨s, hs, href⟩; refine ⟨s, hs, ?_⟩
  rintro _ ⟨x, rfl⟩; obtain ⟨U, hUC, hUsub⟩ := href (mem_range_self x)
  exact ⟨U, ⟨hUC, ⟨x, hUsub (refl_mem_uniformity hs)⟩⟩, hUsub⟩

/-- Constructively, the uniform covers of any (pseudo)metric space form a strongly proper base. -/
theorem UniformCoverStructure.isStronglyProper_toPrecoverBase_ofPseudoMetricSpace (X : Type u)
    [PseudoMetricSpace X] :
    ((UniformCoverStructure.ofPseudoMetricSpace X).toPrecoverBase).IsStronglyProper := by
  rintro C ⟨ε, hε, href⟩; refine ⟨ε, hε, ?_⟩
  rintro _ ⟨x, rfl⟩; obtain ⟨U, hUC, hUsub⟩ := href (mem_range_self x)
  exact ⟨U, ⟨hUC, ⟨x, hUsub (Metric.mem_ball_self hε)⟩⟩, hUsub⟩

end Papers.arxiv_2412_20835
