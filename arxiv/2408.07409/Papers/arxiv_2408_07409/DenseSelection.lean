module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, Branislav Novotný, Jaroslav
   Šupina, "Local and global properties of spaces of minimal usco maps", arXiv:2408.07409v1,
   https://arxiv.org/abs/2408.07409, DOI: https://doi.org/10.1016/j.jmaa.2025.129472. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.MooreSmithNet
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Separation.Regular
public import Papers.arxiv_2408_07409.MinimalUsco

import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Dense Selections and Canonical Two-Point Minimal USCO Maps

This module establishes Neubrunn quasicontinuity, Moore--Smith net subcontinuity and its filter
equivalence, the dense-selection characterization of minimal USCO maps into regular Hausdorff
spaces, and the canonical two-valued minimal USCO maps `F_U^{a,b}` obtained as graph closures of
densely defined two-valued functions `f_U^{a,b}` on `(frontier U)ᶜ`.

## Main declarations

- `Papers.arxiv_2408_07409.IsQuasicontinuous`,
  `Papers.arxiv_2408_07409.IsSubcontinuousOn`,
  `Papers.arxiv_2408_07409.isSubcontinuousOn_iff_filter`,
  `Papers.arxiv_2408_07409.IsDenseSelection`,
  `Papers.arxiv_2408_07409.isUsco_graphClosureOn_of_subcontinuousOn`,
  `Papers.arxiv_2408_07409.isMinimalUsco_iff_exists_denseSelection`: quasicontinuity,
  Moore--Smith subcontinuity, dense selections, and the dense-selection characterization of minimal
  USCO maps into regular Hausdorff spaces.
- `Papers.arxiv_2408_07409.isOpen_compl_frontier`,
  `Papers.arxiv_2408_07409.dense_compl_frontier_of_isOpen`,
  `Papers.arxiv_2408_07409.twoPointDenseFun`,
  `Papers.arxiv_2408_07409.twoPointMinimalUsco`,
  `Papers.arxiv_2408_07409.isMinimalUsco_twoPointMinimalUsco`,
  `Papers.arxiv_2408_07409.twoPointMinimalUsco_Ioi_zero_real`: canonical two-valued densely
  defined functions on `(frontier U)ᶜ`, their minimal USCO graph closures, and concrete real-line
  witnesses.

## Source correspondence

- `main.tex` (`arXiv:2408.07409v1`), Section 2:
  - Lines 129--138 (quasicontinuity, subcontinuity, dense selection):
    `IsQuasicontinuous`, `IsSubcontinuousOn`, `IsDenseSelection`,
    `isMinimalUsco_iff_exists_denseSelection`.
  - Lines 140--150 (two-valued maps `f_U^{a,b}` and `F_U^{a,b}`): `twoPointDenseFun`,
    `twoPointMinimalUsco`, `isMinimalUsco_twoPointMinimalUsco`.

## Formalization Notes

- In `main.tex` line 133 (`arXiv:2408.07409v1`), the definition of dense selection contains a
  typographical misprint `f(x) ∈ F(X)` for `f(x) ∈ F(x)`; `IsDenseSelection` formalizes the
  intended condition `∀ x : A, f x ∈ F x.1`.
-/

public section

namespace Papers.arxiv_2408_07409

open Set Filter Topology

universe u v

/-! ### Quasicontinuity, Moore--Smith subcontinuity, and dense selections -/

section Selections

/-- A function `f : Z → Y` is quasicontinuous in the sense of Neubrunn if for every `z : Z`, every
neighborhood `U ∈ 𝓝 z`, and every neighborhood `V ∈ 𝓝 (f z)`, there exists a nonempty open subset
`G ⊆ U` with `f '' G ⊆ V`. -/
def IsQuasicontinuous {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] (f : Z → Y) : Prop :=
  ∀ (z : Z), ∀ U ∈ 𝓝 z, ∀ V ∈ 𝓝 (f z),
    ∃ G : Set Z, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ f '' G ⊆ V

/-- Definitional unfolding of `IsQuasicontinuous`. -/
theorem isQuasicontinuous_def {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (f : Z → Y) :
    IsQuasicontinuous f =
      ∀ (z : Z), ∀ U ∈ 𝓝 z, ∀ V ∈ 𝓝 (f z),
        ∃ G : Set Z, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ f '' G ⊆ V := by
  rfl

@[simp, grind =]
theorem isQuasicontinuous_iff {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {f : Z → Y} :
    IsQuasicontinuous f ↔
      ∀ (z : Z), ∀ U ∈ 𝓝 z, ∀ V ∈ 𝓝 (f z),
        ∃ G : Set Z, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ f '' G ⊆ V := by
  rfl

/-- Every continuous function is quasicontinuous. -/
theorem isQuasicontinuous_of_continuous {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {f : Z → Y} (hf : Continuous f) :
    IsQuasicontinuous f := by
  intro z U hU V hV
  obtain ⟨G, hGU, hGo, hzG⟩ := mem_nhds_iff.mp (Filter.inter_mem hU (hf.continuousAt hV))
  exact ⟨G, hGo, ⟨z, hzG⟩, fun w hw ↦ (hGU hw).1,
    image_subset_iff.mpr fun w hw ↦ (hGU hw).2⟩

/-- A partially defined function `f : A → Y` on `A : Set X` is subcontinuous on `X` if for every
Moore--Smith net `s : D → A` (indexed in the universe of `X`) whose coercion to `X` converges to a
point `x : X`, the image net `f ∘ s` has a cluster point in `Y`. -/
def IsSubcontinuousOn {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (f : A → Y) : Prop :=
  ∀ ⦃D : Type u⦄ ⦃r : D → D → Prop⦄, IsDirectedRel r →
    ∀ (s : D → A) (x : X), IsNetTendsto r (fun d ↦ (s d : X)) x →
      ∃ y : Y, IsNetClusterPt r (f ∘ s) y

/-- Definitional unfolding of `IsSubcontinuousOn`. -/
theorem isSubcontinuousOn_def {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (f : A → Y) :
    IsSubcontinuousOn A f =
      (∀ ⦃D : Type u⦄ ⦃r : D → D → Prop⦄, IsDirectedRel r →
        ∀ (s : D → A) (x : X), IsNetTendsto r (fun d ↦ (s d : X)) x →
          ∃ y : Y, IsNetClusterPt r (f ∘ s) y) := by
  rfl

@[simp, grind =]
theorem isSubcontinuousOn_iff {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {f : A → Y} :
    IsSubcontinuousOn A f ↔
      ∀ ⦃D : Type u⦄ ⦃r : D → D → Prop⦄, IsDirectedRel r →
        ∀ (s : D → A) (x : X), IsNetTendsto r (fun d ↦ (s d : X)) x →
          ∃ y : Y, IsNetClusterPt r (f ∘ s) y := by
  rfl

/-- Filter characterization of Moore--Smith subcontinuity: `f : A → Y` is subcontinuous on `X` if
and only if every proper filter `ℱ` on `A` whose pushforward to `X` converges to a point `x : X`
has a cluster point along `Filter.map f ℱ` in `Y`. -/
theorem isSubcontinuousOn_iff_filter {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {f : A → Y} :
    IsSubcontinuousOn A f ↔
      ∀ (ℱ : Filter A), ℱ.NeBot → ∀ (x : X),
        Filter.map Subtype.val ℱ ≤ 𝓝 x → ∃ y : Y, ClusterPt y (Filter.map f ℱ) := by
  constructor
  · intro hsub ℱ hℱ x hx
    have hr := isDirectedRel_filterNetRel ℱ
    have hnet := netFilter_filterNet ℱ
    have htend : IsNetTendsto (filterNetRel ℱ)
        (fun d ↦ ((filterNet ℱ d : A) : X)) x := by
      rw [isNetTendsto_iff_netFilter_le hr]
      have hmap : Filter.map (Subtype.val : A → X)
            (netFilter (filterNetRel ℱ) (filterNet ℱ)) =
          netFilter (filterNetRel ℱ) (fun d ↦ ((filterNet ℱ d : A) : X)) := by
        rw [netFilter_def, netFilter_def, Filter.map_map]
        rfl
      rw [← hmap, hnet]
      exact hx
    obtain ⟨y, hy⟩ := hsub hr (filterNet ℱ) x htend
    rw [isNetClusterPt_iff_clusterPt hr] at hy
    have hmapf : Filter.map f (netFilter (filterNetRel ℱ) (filterNet ℱ)) =
        netFilter (filterNetRel ℱ) (f ∘ filterNet ℱ) := by
      rw [netFilter_def, netFilter_def, Filter.map_map]
    rw [← hmapf, hnet] at hy
    exact ⟨y, hy⟩
  · intro hflt D r hr s x htend
    have hmapx : Filter.map (Subtype.val : A → X) (netFilter r s) =
        netFilter r (fun d ↦ ((s d : A) : X)) := by
      rw [netFilter_def, netFilter_def, Filter.map_map]
      rfl
    have hmapf : Filter.map f (netFilter r s) = netFilter r (f ∘ s) := by
      rw [netFilter_def, netFilter_def, Filter.map_map]
    rw [isNetTendsto_iff_netFilter_le hr, ← hmapx] at htend
    obtain ⟨y, hy⟩ := hflt (netFilter r s) (hr.neBot_netFilter s) x htend
    refine ⟨y, ?_⟩
    rw [isNetClusterPt_iff_clusterPt hr, ← hmapf]
    exact hy

/-- Every partial selection `f : A → Y` of an USCO multifunction `F : X → Set Y` is subcontinuous
on `X`. -/
theorem IsUsco.isSubcontinuousOn {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {F : X → Set Y} (hF : IsUsco F)
    {A : Set X} {f : A → Y} (hf : ∀ x : A, f x ∈ F x.1) :
    IsSubcontinuousOn A f := by
  rw [isSubcontinuousOn_iff_filter]
  intro ℱ hℱ x hx
  by_contra! hno
  have hdisj : ∀ y : F x, ∃ V : Set Y, (y.1 ∈ V ∧ IsOpen V) ∧ Vᶜ ∈ Filter.map f ℱ := by
    intro y
    have hy : Disjoint (𝓝 y.1) (Filter.map f ℱ) :=
      disjoint_iff.mpr (not_neBot.mp (hno y.1))
    obtain ⟨V, hVy, hVc⟩ := (nhds_basis_opens y.1).disjoint_iff_left.mp hy
    exact ⟨V, hVy, hVc⟩
  choose V hVo hVc using hdisj
  obtain ⟨t, ht⟩ := (hF.isCompact x).elim_finite_subcover V (fun y ↦ (hVo y).2)
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, (hVo ⟨y, hy⟩).1⟩
  let W : Set Y := ⋃ y ∈ t, V y
  have hW_open : IsOpen W := isOpen_biUnion fun y _ ↦ (hVo y).2
  have hW_mem : W ∈ Filter.map f ℱ := by
    have hpre : F ⁻¹' Iic W ∈ 𝓝 x :=
      upperHemicontinuous_iff_forall_isOpen.mp hF.upperHemicontinuous x W hW_open ht
    have haW : Subtype.val ⁻¹' (F ⁻¹' Iic W) ∈ ℱ := hx hpre
    exact Filter.mem_map.mpr (Filter.mem_of_superset haW fun a ha ↦ ha (hf a))
  have hWc_mem : Wᶜ ∈ Filter.map f ℱ := by
    have hinter : (⋂ y ∈ t, (V y)ᶜ) ∈ Filter.map f ℱ :=
      (biInter_finset_mem t).mpr fun y _ ↦ hVc y
    simpa only [W, compl_iUnion₂] using hinter
  have hbot : (∅ : Set Y) ∈ Filter.map f ℱ := by
    simpa only [inter_compl_self] using Filter.inter_mem hW_mem hWc_mem
  exact (hℱ.map f).ne (empty_mem_iff_bot.mp hbot)

/-- A function `f : A → Y` defined on `A : Set X` is a dense selection of `F : X → Set Y` if `A` is
dense in `X` and `f x ∈ F x` for every `x : A`. -/
def IsDenseSelection {X Y : Type*} [TopologicalSpace X]
    (F : X → Set Y) {A : Set X} (f : A → Y) : Prop :=
  Dense A ∧ ∀ x : A, f x ∈ F x.1

/-- Definitional unfolding of `IsDenseSelection`. -/
theorem isDenseSelection_def {X Y : Type*} [TopologicalSpace X]
    (F : X → Set Y) {A : Set X} (f : A → Y) :
    IsDenseSelection F f = (Dense A ∧ ∀ x : A, f x ∈ F x.1) := by
  rfl

@[simp, grind =]
theorem isDenseSelection_iff {X Y : Type*} [TopologicalSpace X]
    {F : X → Set Y} {A : Set X} {f : A → Y} :
    IsDenseSelection F f ↔ Dense A ∧ ∀ x : A, f x ∈ F x.1 := by
  rfl

private lemma clusterPt_mem_graphClosureOn {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {f : A → Y}
    {ℱ : Filter A} {x : X} {y : Y}
    (hx : Filter.map Subtype.val ℱ ≤ 𝓝 x) (hy : ClusterPt y (Filter.map f ℱ)) :
    y ∈ graphClosureOn A f x := by
  rw [mem_graphClosureOn, mem_closure_iff_nhds]
  intro W hW
  obtain ⟨U, hU, V, hV, hUVW⟩ := mem_nhds_prod_iff.mp hW
  have hU_mem : Subtype.val ⁻¹' U ∈ ℱ := hx hU
  obtain ⟨_, hfaV, a, haU, rfl⟩ :=
    clusterPt_iff_nonempty.mp hy hV (Filter.image_mem_map hU_mem)
  refine ⟨(a.1, f a), hUVW ⟨haU, hfaV⟩, ?_⟩
  rw [mem_partialGraph]
  exact ⟨a.2, rfl⟩

private lemma graphClosureOn_subset_closure_of_isOpen {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {f : A → Y}
    {O : Set X} {W : Set Y} (hO : IsOpen O) (hfOW : ∀ a : A, (a : X) ∈ O → f a ∈ W)
    {x : X} (hxO : x ∈ O) :
    graphClosureOn A f x ⊆ closure W := by
  intro y hy
  rw [mem_graphClosureOn, mem_closure_iff_nhds] at hy
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨⟨z, w⟩, ⟨hzO, hwV⟩, hp⟩ := hy (O ×ˢ V) (prod_mem_nhds (hO.mem_nhds hxO) hV)
  rw [mem_partialGraph] at hp
  rcases hp with ⟨hzA, hfz⟩
  exact ⟨f ⟨z, hzA⟩, hfz.symm ▸ hwV, hfOW ⟨z, hzA⟩ hzO⟩

/-- If `A` is dense in `X` and `f : A → Y` is subcontinuous on `X` with values in a regular space
`Y`, then its graph closure `graphClosureOn A f` is an USCO multifunction. -/
theorem isUsco_graphClosureOn_of_subcontinuousOn {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace Y]
    {A : Set X} (hA : Dense A) {f : A → Y} (hf : IsSubcontinuousOn A f) :
    IsUsco (graphClosureOn A f) := by
  have hflt := isSubcontinuousOn_iff_filter.mp hf
  have hne : ∀ x : X, (graphClosureOn A f x).Nonempty := fun x ↦ by
    let ℱ : Filter A := Filter.comap Subtype.val (𝓝 x)
    have hℱ : ℱ.NeBot := Filter.comap_neBot fun t ht ↦ by
      obtain ⟨z, hzt, hzA⟩ := mem_closure_iff_nhds.mp (hA x) t ht
      exact ⟨⟨z, hzA⟩, hzt⟩
    obtain ⟨y, hy⟩ := hflt ℱ hℱ x Filter.map_comap_le
    exact ⟨y, clusterPt_mem_graphClosureOn Filter.map_comap_le hy⟩
  have hcomp : ∀ x : X, IsCompact (graphClosureOn A f x) := fun x ↦ by
    rw [isCompact_iff_ultrafilter_le_nhds']
    intro 𝒰 hS
    let I := {p : Set X × Set Y // p.1 ∈ 𝓝 x ∧ IsOpen p.2 ∧ p.2 ∈ 𝒰}
    have hI_ne : Nonempty I :=
      ⟨⟨(Set.univ, Set.univ), Filter.univ_mem, isOpen_univ, Filter.univ_mem⟩⟩
    let B : I → Set A := fun p ↦ {a : A | (a : X) ∈ p.1.1 ∧ f a ∈ p.1.2}
    have hB_ne : ∀ p : I, (B p).Nonempty := fun p ↦ by
      obtain ⟨y₀, hy₀S, hy₀V⟩ := Filter.nonempty_of_mem (Filter.inter_mem hS p.2.2.2)
      rw [mem_graphClosureOn, mem_closure_iff_nhds] at hy₀S
      obtain ⟨⟨z, w⟩, ⟨hzU, hwV⟩, hp⟩ :=
        hy₀S (p.1.1 ×ˢ p.1.2) (prod_mem_nhds p.2.1 (p.2.2.1.mem_nhds hy₀V))
      rw [mem_partialGraph] at hp
      rcases hp with ⟨hzA, hfz⟩
      exact ⟨⟨z, hzA⟩, hzU, hfz.symm ▸ hwV⟩
    have hdir : Directed (· ≥ ·) (fun p : I ↦ 𝓟 (B p)) := fun p₁ p₂ ↦ by
      refine ⟨⟨(p₁.1.1 ∩ p₂.1.1, p₁.1.2 ∩ p₂.1.2),
        Filter.inter_mem p₁.2.1 p₂.2.1, p₁.2.2.1.inter p₂.2.2.1,
        Filter.inter_mem p₁.2.2.2 p₂.2.2.2⟩,
        le_principal_iff.mpr fun a ha ↦ ⟨ha.1.1, ha.2.1⟩,
        le_principal_iff.mpr fun a ha ↦ ⟨ha.1.2, ha.2.2⟩⟩
    let ℱ : Filter A := ⨅ p : I, 𝓟 (B p)
    have hℱ : ℱ.NeBot :=
      @Filter.iInf_neBot_of_directed' _ _ _ hI_ne hdir fun p ↦
        (hB_ne p).principal_neBot
    have hℱx : Filter.map Subtype.val ℱ ≤ 𝓝 x := fun U hU ↦ by
      let p : I := ⟨(U, Set.univ), hU, isOpen_univ, Filter.univ_mem⟩
      exact Filter.mem_map.mpr <|
        Filter.mem_of_superset (mem_iInf_of_mem p (mem_principal_self (B p)))
          fun a ha ↦ ha.1
    obtain ⟨y, hy⟩ := hflt ℱ hℱ x hℱx
    refine ⟨y, clusterPt_mem_graphClosureOn hℱx hy, fun W hW ↦ ?_⟩
    obtain ⟨C, hC_nhds, hC_closed, hCW⟩ := exists_mem_nhds_isClosed_subset hW
    have hC_mem : C ∈ 𝒰 := by
      by_contra hC_not
      have hCc_mem : Cᶜ ∈ 𝒰 := Ultrafilter.compl_mem_iff_notMem.mpr hC_not
      let p : I := ⟨(Set.univ, Cᶜ), Filter.univ_mem, hC_closed.isOpen_compl, hCc_mem⟩
      have hfCc : Cᶜ ∈ Filter.map f ℱ :=
        Filter.mem_map.mpr <|
          Filter.mem_of_superset (mem_iInf_of_mem p (mem_principal_self (B p)))
            fun a ha ↦ ha.2
      obtain ⟨z, hzC, hzCc⟩ := clusterPt_iff_nonempty.mp hy hC_nhds hfCc
      exact hzCc hzC
    exact Filter.mem_of_superset hC_mem hCW
  refine isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr fun x W hW hFW ↦ ?_,
    fun x ↦ ⟨hne x, hcomp x⟩⟩
  obtain ⟨W₁, hW₁, hFW₁, hclW₁⟩ :=
    (hcomp x).exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hFW)
  have hexO : ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ a : A, (a : X) ∈ O → f a ∈ W₁ := by
    by_contra! hbad
    let ℱ : Filter A := Filter.comap Subtype.val (𝓝 x) ⊓ 𝓟 (f ⁻¹' W₁ᶜ)
    have hbas : ℱ.HasBasis (fun O : Set X ↦ x ∈ O ∧ IsOpen O)
        (fun O ↦ Subtype.val ⁻¹' O ∩ f ⁻¹' W₁ᶜ) :=
      ((nhds_basis_opens x).comap Subtype.val).inf_principal (f ⁻¹' W₁ᶜ)
    have hℱ : ℱ.NeBot := hbas.neBot_iff.mpr fun ⟨hxO, hO⟩ ↦ hbad _ hO hxO
    have hℱx : Filter.map Subtype.val ℱ ≤ 𝓝 x :=
      (Filter.map_mono inf_le_left).trans Filter.map_comap_le
    obtain ⟨y, hy⟩ := hflt ℱ hℱ x hℱx
    have hyW₁ : y ∈ W₁ := hFW₁ (clusterPt_mem_graphClosureOn hℱx hy)
    have hfW₁c : W₁ᶜ ∈ Filter.map f ℱ :=
      Filter.mem_map.mpr (Filter.mem_inf_of_right (mem_principal_self _))
    obtain ⟨z, hzW₁, hzW₁c⟩ := clusterPt_iff_nonempty.mp hy (hW₁.mem_nhds hyW₁) hfW₁c
    exact hzW₁c hzW₁
  obtain ⟨O, hO, hxO, hfOW₁⟩ := hexO
  exact ⟨O, hO, hxO, iUnion₂_subset fun x' hx'O ↦
    (graphClosureOn_subset_closure_of_isOpen hO hfOW₁ hx'O).trans hclW₁⟩

/-- A multifunction `F : X → Set Y` into a regular Hausdorff space is minimal USCO if and only if
`F` admits a dense selection `f : A → Y` that is subcontinuous on `X` and quasicontinuous on `A`
with `graphClosureOn A f = F`. -/
theorem isMinimalUsco_iff_exists_denseSelection {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [RegularSpace Y]
    {F : X → Set Y} :
    IsMinimalUsco F ↔
      ∃ (A : Set X) (f : A → Y),
        IsDenseSelection F f ∧ IsSubcontinuousOn A f ∧ IsQuasicontinuous f ∧
          graphClosureOn A f = F := by
  constructor
  · intro hF
    let A : Set X := Set.univ
    let f : A → Y := fun x ↦ (hF.isUsco.nonempty x.1).choose
    have hsel : ∀ x : A, f x ∈ F x.1 := fun x ↦ (hF.isUsco.nonempty x.1).choose_spec
    have hsub : IsSubcontinuousOn A f := hF.isUsco.isSubcontinuousOn hsel
    have hqc : IsQuasicontinuous f := by
      intro z U hU V hV
      obtain ⟨U₀, hU₀U, hU₀_open, hzU₀⟩ := mem_nhds_iff.mp hU
      obtain ⟨O, hO, hOU₀⟩ := isOpen_induced_iff.mp hU₀_open
      obtain ⟨W, hWV, hW, hfzW⟩ := mem_nhds_iff.mp hV
      have hzO : z.1 ∈ O := (Set.ext_iff.mp hOU₀ z).mpr hzU₀
      obtain ⟨G₀, hG₀, ⟨x₀, hx₀⟩, hG₀O, hFG₀⟩ :=
        hF.exists_isOpen_subset_of_inter_nonempty hO hW
          ⟨z.1, hzO, f z, hsel z, hfzW⟩
      refine ⟨Subtype.val ⁻¹' G₀, hG₀.preimage continuous_subtype_val,
        ⟨⟨x₀, trivial⟩, hx₀⟩, ?_, ?_⟩
      · exact fun a ha ↦ hU₀U ((Set.ext_iff.mp hOU₀ a).mp (hG₀O ha))
      · rintro _ ⟨a, ha, rfl⟩
        exact hWV (hFG₀ a.1 ha (hsel a))
    have hcl_le : ∀ x, graphClosureOn A f x ⊆ F x := by
      have hp : partialGraph A f ⊆ multifunGraph F := by
        rintro ⟨x, y⟩ hy
        rw [mem_partialGraph] at hy
        rcases hy with ⟨hx, hfx⟩
        rw [mem_multifunGraph]
        exact hfx ▸ hsel ⟨x, hx⟩
      have hcl : closure (partialGraph A f) ⊆ multifunGraph F :=
        closure_minimal hp hF.isUsco.isClosed_multifunGraph
      exact fun x y hy ↦ (mem_multifunGraph (p := (x, y))).mp (hcl (mem_graphClosureOn.mp hy))
    have hcl_eq : graphClosureOn A f = F :=
      hF.eq_of_le (isUsco_graphClosureOn_of_subcontinuousOn dense_univ hsub) hcl_le
    exact ⟨A, f, ⟨dense_univ, hsel⟩, hsub, hqc, hcl_eq⟩
  · rintro ⟨A, f, hds, hsub, hqc, rfl⟩
    rw [isMinimalUsco_iff_forall_isOpen]
    refine ⟨isUsco_graphClosureOn_of_subcontinuousOn hds.1 hsub,
      fun U W hU hW ⟨x₀, hx₀U, y₀, hy₀F, hy₀W⟩ ↦ ?_⟩
    rw [mem_graphClosureOn, mem_closure_iff_nhds] at hy₀F
    obtain ⟨⟨z₀, w₀⟩, ⟨hz₀U, hfz₀W⟩, hp⟩ :=
      hy₀F (U ×ˢ W) (prod_mem_nhds (hU.mem_nhds hx₀U) (hW.mem_nhds hy₀W))
    rw [mem_partialGraph] at hp
    rcases hp with ⟨hz₀A, hfz₀⟩
    let a₀ : A := ⟨z₀, hz₀A⟩
    obtain ⟨W₁, ⟨hfa₀W₁, hW₁⟩, hclW₁⟩ :=
      (hasBasis_opens_closure (f a₀)).mem_iff.mp (hW.mem_nhds (hfz₀.symm ▸ hfz₀W))
    obtain ⟨G, hG_open, ⟨a₁, ha₁G⟩, hGU, hfGW₁⟩ :=
      hqc a₀ (Subtype.val ⁻¹' U) ((hU.preimage continuous_subtype_val).mem_nhds hz₀U)
        W₁ (hW₁.mem_nhds hfa₀W₁)
    obtain ⟨O₀, hO₀, hO₀G⟩ := isOpen_induced_iff.mp hG_open
    have ha₁O : (a₁ : X) ∈ U ∩ O₀ := ⟨hGU ha₁G, (Set.ext_iff.mp hO₀G a₁).mpr ha₁G⟩
    refine ⟨a₁.1, ha₁O.1, ?_⟩
    refine (graphClosureOn_subset_closure_of_isOpen (hU.inter hO₀) ?_ ha₁O).trans hclW₁
    intro a haO
    exact hfGW₁ ⟨a, (Set.ext_iff.mp hO₀G a).mp haO.2, rfl⟩

end Selections

/-! ### Canonical two-valued dense selections and minimal USCO maps -/

section TwoPointMaps

/-- The complement `(frontier U)ᶜ` of the frontier of any set `U` is open. -/
theorem isOpen_compl_frontier {X : Type*} [TopologicalSpace X] (U : Set X) :
    IsOpen (frontier U)ᶜ :=
  isClosed_frontier.isOpen_compl

/-- For every open set `U ⊆ X`, the complement `(frontier U)ᶜ` of its frontier is dense in `X`. -/
theorem dense_compl_frontier_of_isOpen {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) :
    Dense (frontier U)ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl, ← frontier_compl]
  exact interior_frontier hU.isClosed_compl

/-- The canonical two-valued function on `(frontier U)ᶜ` taking the value `a` on `U` and `b`
outside `U`. -/
noncomputable def twoPointDenseFun {X Y : Type*} [TopologicalSpace X]
    (U : Set X) (a b : Y) : ↥(frontier U)ᶜ → Y :=
  fun x ↦ by classical exact if (x : X) ∈ U then a else b

/-- Definitional unfolding of `twoPointDenseFun`. -/
theorem twoPointDenseFun_def {X Y : Type*} [TopologicalSpace X]
    (U : Set X) (a b : Y) :
    twoPointDenseFun U a b = fun x ↦ by classical exact if (x : X) ∈ U then a else b := by
  rfl

@[simp]
theorem twoPointDenseFun_of_mem {X Y : Type*} [TopologicalSpace X]
    {U : Set X} (a b : Y) {x : ↥(frontier U)ᶜ} (hx : (x : X) ∈ U) :
    twoPointDenseFun U a b x = a := by
  rw [twoPointDenseFun_def]
  exact ite_eq_left hx

@[simp]
theorem twoPointDenseFun_of_notMem {X Y : Type*} [TopologicalSpace X]
    {U : Set X} (a b : Y) {x : ↥(frontier U)ᶜ} (hx : (x : X) ∉ U) :
    twoPointDenseFun U a b x = b := by
  rw [twoPointDenseFun_def]
  exact ite_eq_right hx

/-- Outside `closure U`, `twoPointDenseFun U a b` takes the value `b`. -/
theorem twoPointDenseFun_of_notMem_closure {X Y : Type*} [TopologicalSpace X]
    {U : Set X} (a b : Y) {x : ↥(frontier U)ᶜ} (hx : (x : X) ∉ closure U) :
    twoPointDenseFun U a b x = b :=
  twoPointDenseFun_of_notMem a b fun hxU ↦ hx (subset_closure hxU)

/-- Every value of `twoPointDenseFun U a b` belongs to the two-element set `{a, b}`. -/
theorem twoPointDenseFun_mem_pair {X Y : Type*} [TopologicalSpace X]
    (U : Set X) (a b : Y) (x : ↥(frontier U)ᶜ) :
    twoPointDenseFun U a b x ∈ ({a, b} : Set Y) := by
  by_cases hx : (x : X) ∈ U <;> simp [hx]

/-- `twoPointDenseFun U a b` is continuous on `(frontier U)ᶜ`. -/
theorem continuous_twoPointDenseFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (a b : Y) :
    Continuous (twoPointDenseFun U a b) := by
  rw [continuous_def]
  intro V _
  have hmem : ∀ x : ↥(frontier U)ᶜ, ((x : X) ∈ U ↔ (x : X) ∈ interior U) := fun x ↦
    ⟨fun hxU ↦ by_contra fun hxI ↦ x.2 ⟨subset_closure hxU, hxI⟩,
      fun hxI ↦ interior_subset hxI⟩
  have hnot : ∀ x : ↥(frontier U)ᶜ, ((x : X) ∉ U ↔ (x : X) ∈ (closure U)ᶜ) := fun x ↦
    ⟨fun hxU hxcl ↦ x.2 ⟨hxcl, fun hxI ↦ hxU (interior_subset hxI)⟩,
      fun hxcl hxU ↦ hxcl (subset_closure hxU)⟩
  by_cases ha : a ∈ V <;> by_cases hb : b ∈ V
  · have hpre : twoPointDenseFun U a b ⁻¹' V = Set.univ := by
      ext x
      by_cases hx : (x : X) ∈ U <;> simp [hx, ha, hb]
    rw [hpre]
    exact isOpen_univ
  · have hpre : twoPointDenseFun U a b ⁻¹' V = Subtype.val ⁻¹' interior U := by
      ext x
      by_cases hx : (x : X) ∈ U
      · simp [hx, ha, (hmem x).mp hx]
      · simp [hx, hb, (hmem x).not.mp hx]
    rw [hpre]
    exact isOpen_interior.preimage continuous_subtype_val
  · have hpre : twoPointDenseFun U a b ⁻¹' V = Subtype.val ⁻¹' (closure U)ᶜ := by
      ext x
      by_cases hx : (x : X) ∈ U
      · simpa [hx, ha] using subset_closure hx
      · simpa [hx, hb] using (hnot x).mp hx
    rw [hpre]
    exact isClosed_closure.isOpen_compl.preimage continuous_subtype_val
  · have hpre : twoPointDenseFun U a b ⁻¹' V = ∅ := by
      ext x
      by_cases hx : (x : X) ∈ U <;> simp [hx, ha, hb]
    rw [hpre]
    exact isOpen_empty

/-- `twoPointDenseFun U a b` is quasicontinuous on `(frontier U)ᶜ`. -/
theorem isQuasicontinuous_twoPointDenseFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (a b : Y) :
    IsQuasicontinuous (twoPointDenseFun U a b) :=
  isQuasicontinuous_of_continuous (continuous_twoPointDenseFun U a b)

/-- `twoPointDenseFun U a b` is subcontinuous on `X`. -/
theorem isSubcontinuousOn_twoPointDenseFun {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (U : Set X) (a b : Y) :
    IsSubcontinuousOn (frontier U)ᶜ (twoPointDenseFun U a b) := by
  rw [isSubcontinuousOn_iff_filter]
  intro ℱ hℱ _ _
  have hle : Filter.map (twoPointDenseFun U a b) ℱ ≤ 𝓟 ({a, b} : Set Y) :=
    le_principal_iff.mpr (Filter.mem_map.mpr
      (Filter.univ_mem' fun z ↦ twoPointDenseFun_mem_pair U a b z))
  have _ : (Filter.map (twoPointDenseFun U a b) ℱ).NeBot := hℱ.map _
  obtain ⟨y, -, hy⟩ := (isCompact_singleton.insert a).exists_clusterPt hle
  exact ⟨y, hy⟩

/-- The canonical two-valued multifunction obtained as the graph closure in `X × Y` of
`twoPointDenseFun U a b`. -/
noncomputable def twoPointMinimalUsco {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (a b : Y) : X → Set Y :=
  graphClosureOn (frontier U)ᶜ (twoPointDenseFun U a b)

/-- Definitional unfolding of `twoPointMinimalUsco`. -/
theorem twoPointMinimalUsco_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (a b : Y) :
    twoPointMinimalUsco U a b = graphClosureOn (frontier U)ᶜ (twoPointDenseFun U a b) := by
  rfl

/-- For an open set `U ⊆ X`, `twoPointDenseFun U a b` is a dense selection of
`twoPointMinimalUsco U a b`. -/
theorem isDenseSelection_twoPointDenseFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} (hU : IsOpen U) (a b : Y) :
    IsDenseSelection (twoPointMinimalUsco U a b) (twoPointDenseFun U a b) :=
  ⟨dense_compl_frontier_of_isOpen hU, apply_mem_graphClosureOn (twoPointDenseFun U a b)⟩

/-- For an open set `U ⊆ X`, `a` belongs to `twoPointMinimalUsco U a b x` at every `x ∈ closure U`.
-/
theorem mem_twoPointMinimalUsco_left_of_mem_closure {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {U : Set X} (a b : Y)
    (hU : IsOpen U) {x : X} (hx : x ∈ closure U) :
    a ∈ twoPointMinimalUsco U a b x := by
  rw [twoPointMinimalUsco_def, mem_graphClosureOn, mem_closure_iff_nhds]
  intro W hW
  obtain ⟨O, hO, V, hV, hOVW⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨z, hzO, hzU⟩ := mem_closure_iff_nhds.mp hx O hO
  have hzF : z ∈ (frontier U)ᶜ := fun hzf ↦ (hU.frontier_eq ▸ hzf).2 hzU
  refine ⟨(z, a), hOVW ⟨hzO, mem_of_mem_nhds hV⟩, ?_⟩
  rw [mem_partialGraph]
  exact ⟨hzF, twoPointDenseFun_of_mem a b (x := ⟨z, hzF⟩) hzU⟩

/-- At every `x ∈ closure (closure U)ᶜ`, `b` belongs to `twoPointMinimalUsco U a b x`. -/
theorem mem_twoPointMinimalUsco_right_of_mem_closure_compl {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (U : Set X) (a b : Y)
    {x : X} (hx : x ∈ closure (closure U)ᶜ) :
    b ∈ twoPointMinimalUsco U a b x := by
  rw [twoPointMinimalUsco_def, mem_graphClosureOn, mem_closure_iff_nhds]
  intro W hW
  obtain ⟨O, hO, V, hV, hOVW⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨z, hzO, hzcl⟩ := mem_closure_iff_nhds.mp hx O hO
  have hzF : z ∈ (frontier U)ᶜ := fun hzf ↦ hzcl (frontier_subset_closure hzf)
  refine ⟨(z, b), hOVW ⟨hzO, mem_of_mem_nhds hV⟩, ?_⟩
  rw [mem_partialGraph]
  exact ⟨hzF, twoPointDenseFun_of_notMem_closure a b (x := ⟨z, hzF⟩) hzcl⟩

/-- Into a `T₁` space `Y`, every value `twoPointMinimalUsco U a b x` is contained in `{a, b}`. -/
theorem twoPointMinimalUsco_subset_pair {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    (U : Set X) (a b : Y) (x : X) :
    twoPointMinimalUsco U a b x ⊆ {a, b} := by
  have hp : partialGraph (frontier U)ᶜ (twoPointDenseFun U a b) ⊆ Set.univ ×ˢ ({a, b} : Set Y) := by
    rintro ⟨z, y⟩ hy
    rw [mem_partialGraph] at hy
    rcases hy with ⟨hz, hfz⟩
    exact ⟨trivial, hfz ▸ twoPointDenseFun_mem_pair U a b ⟨z, hz⟩⟩
  have hcl : IsClosed (Set.univ ×ˢ ({a, b} : Set Y)) :=
    (isClosed_univ (X := X)).prod ((Set.finite_singleton b).insert a).isClosed
  intro y hy
  rw [twoPointMinimalUsco_def, mem_graphClosureOn] at hy
  exact (closure_minimal hp hcl hy).2

/-- Into a `T₁` space `Y`, for an open set `U ⊆ X` and `x ∈ U`, `twoPointMinimalUsco U a b x = {a}`.
-/
theorem twoPointMinimalUsco_of_mem {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {U : Set X} (a b : Y) (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    twoPointMinimalUsco U a b x = {a} := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (singleton_subset_iff.mpr (mem_twoPointMinimalUsco_left_of_mem_closure a b hU
      (subset_closure hx)))
  by_contra hya
  have hnhds : U ×ˢ ({a} : Set Y)ᶜ ∈ 𝓝 (x, y) :=
    prod_mem_nhds (hU.mem_nhds hx) (isClosed_singleton.isOpen_compl.mem_nhds hya)
  rw [twoPointMinimalUsco_def, mem_graphClosureOn, mem_closure_iff_nhds] at hy
  obtain ⟨⟨z, w⟩, ⟨hzU, hza⟩, hp⟩ := hy _ hnhds
  rw [mem_partialGraph] at hp
  rcases hp with ⟨hzF, hfz⟩
  exact hza (hfz.symm.trans (twoPointDenseFun_of_mem a b (x := ⟨z, hzF⟩) hzU))

/-- Into a `T₁` space `Y`, for `x ∉ closure U`, `twoPointMinimalUsco U a b x = {b}`. -/
theorem twoPointMinimalUsco_of_notMem_closure {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {U : Set X} (a b : Y) {x : X} (hx : x ∉ closure U) :
    twoPointMinimalUsco U a b x = {b} := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (singleton_subset_iff.mpr (mem_twoPointMinimalUsco_right_of_mem_closure_compl U a b
      (subset_closure hx)))
  by_contra hyb
  have hnhds : (closure U)ᶜ ×ˢ ({b} : Set Y)ᶜ ∈ 𝓝 (x, y) :=
    prod_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hx)
      (isClosed_singleton.isOpen_compl.mem_nhds hyb)
  rw [twoPointMinimalUsco_def, mem_graphClosureOn, mem_closure_iff_nhds] at hy
  obtain ⟨⟨z, w⟩, ⟨hzcl, hzb⟩, hp⟩ := hy _ hnhds
  rw [mem_partialGraph] at hp
  rcases hp with ⟨hzF, hfz⟩
  exact hzb (hfz.symm.trans (twoPointDenseFun_of_notMem_closure a b (x := ⟨z, hzF⟩) hzcl))

/-- Into a `T₁` space `Y`, at any point `x` lying in both `closure U` and `closure (closure U)ᶜ` for
an open set `U ⊆ X`, `twoPointMinimalUsco U a b x = {a, b}`. -/
theorem twoPointMinimalUsco_of_mem_closure_and_closure_compl {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {U : Set X} (a b : Y) (hU : IsOpen U)
    {x : X} (hx₁ : x ∈ closure U) (hx₂ : x ∈ closure (closure U)ᶜ) :
    twoPointMinimalUsco U a b x = {a, b} :=
  Subset.antisymm (twoPointMinimalUsco_subset_pair U a b x)
    (pair_subset_iff.mpr ⟨mem_twoPointMinimalUsco_left_of_mem_closure a b hU hx₁,
      mem_twoPointMinimalUsco_right_of_mem_closure_compl U a b hx₂⟩)

@[simp]
theorem twoPointMinimalUsco_same {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {U : Set X} (hU : IsOpen U) (a : Y) :
    twoPointMinimalUsco U a a = fun _ ↦ {a} := by
  ext x y
  constructor
  · intro hy
    have hsub := twoPointMinimalUsco_subset_pair U a a x hy
    simpa using hsub
  · intro hy
    rw [mem_singleton_iff] at hy
    rw [hy]
    by_cases hx : x ∈ closure U
    · exact mem_twoPointMinimalUsco_left_of_mem_closure a a hU hx
    · exact mem_twoPointMinimalUsco_right_of_mem_closure_compl U a a (subset_closure hx)

/-- For every open set `U ⊆ X` and points `a, b` in a Hausdorff space `Y`,
`twoPointMinimalUsco U a b` is a minimal USCO multifunction. -/
theorem isMinimalUsco_twoPointMinimalUsco {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {U : Set X} (hU : IsOpen U) (a b : Y) :
    IsMinimalUsco (twoPointMinimalUsco U a b) := by
  have hpair_usco : IsUsco (fun _ : X ↦ ({a, b} : Set Y)) :=
    isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr fun _ V _ hV ↦
        ⟨Set.univ, isOpen_univ, trivial, iUnion₂_subset fun _ _ ↦ hV⟩,
      fun _ ↦ ⟨⟨a, mem_insert a {b}⟩, isCompact_singleton.insert a⟩⟩
  have hne : ∀ x : X, (twoPointMinimalUsco U a b x).Nonempty := fun x ↦ by
    by_cases hx : x ∈ closure U
    · exact ⟨a, mem_twoPointMinimalUsco_left_of_mem_closure a b hU hx⟩
    · exact ⟨b, mem_twoPointMinimalUsco_right_of_mem_closure_compl U a b (subset_closure hx)⟩
  have hclosed : IsClosed (multifunGraph (twoPointMinimalUsco U a b)) :=
    isClosed_multifunGraph_graphClosureOn (frontier U)ᶜ (twoPointDenseFun U a b)
  have husco : IsUsco (twoPointMinimalUsco U a b) :=
    hpair_usco.of_le_of_isClosed_multifunGraph
      (twoPointMinimalUsco_subset_pair U a b) hne hclosed
  rw [isMinimalUsco_iff_forall_isOpen]
  refine ⟨husco, fun O W hO hW ⟨x₀, hx₀O, y₀, hy₀F, hy₀W⟩ ↦ ?_⟩
  rw [twoPointMinimalUsco_def, mem_graphClosureOn, mem_closure_iff_nhds] at hy₀F
  obtain ⟨⟨x', w'⟩, ⟨hx'O, hy'W⟩, hp⟩ :=
    hy₀F (O ×ˢ W) (prod_mem_nhds (hO.mem_nhds hx₀O) (hW.mem_nhds hy₀W))
  rw [mem_partialGraph] at hp
  rcases hp with ⟨hx'F, hfx'⟩
  refine ⟨x', hx'O, ?_⟩
  by_cases hx'U : x' ∈ U
  · have haW : a ∈ W := by
      rw [← hfx', twoPointDenseFun_of_mem a b (x := ⟨x', hx'F⟩) hx'U] at hy'W
      exact hy'W
    rw [twoPointMinimalUsco_of_mem a b hU hx'U]
    exact singleton_subset_iff.mpr haW
  · have hx'cl : x' ∉ closure U := fun hcl ↦ hx'F (hU.frontier_eq.symm ▸ ⟨hcl, hx'U⟩)
    have hbW : b ∈ W := by
      rw [← hfx', twoPointDenseFun_of_notMem a b (x := ⟨x', hx'F⟩) hx'U] at hy'W
      exact hy'W
    rw [twoPointMinimalUsco_of_notMem_closure a b hx'cl]
    exact singleton_subset_iff.mpr hbW

/-- Concrete witness on `ℝ`: the minimal USCO multifunction
`twoPointMinimalUsco (Set.Ioi (0 : ℝ)) 0 1` evaluates at the boundary point `0` to the genuinely
two-element compact set `{0, 1}`. -/
theorem twoPointMinimalUsco_Ioi_zero_real :
    twoPointMinimalUsco (Set.Ioi (0 : ℝ)) (0 : ℝ) 1 0 = {0, 1} := by
  refine twoPointMinimalUsco_of_mem_closure_and_closure_compl (0 : ℝ) 1 isOpen_Ioi ?_ ?_
  · rw [closure_Ioi]
    exact show (0 : ℝ) ∈ Ici 0 from le_rfl
  · rw [closure_Ioi, compl_Ici, closure_Iio]
    exact show (0 : ℝ) ∈ Iic 0 from le_rfl

end TwoPointMaps

attribute [nolint defsWithUnderscore] IsQuasicontinuous IsSubcontinuousOn IsDenseSelection
  twoPointDenseFun twoPointMinimalUsco

end Papers.arxiv_2408_07409
