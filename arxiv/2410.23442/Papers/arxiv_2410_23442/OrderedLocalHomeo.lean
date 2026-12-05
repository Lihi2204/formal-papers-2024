module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuznetsov Evgeny, "Etale algebras over
   finite Heyting algebras", arXiv:2410.23442 (v1), https://arxiv.org/abs/2410.23442. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23442.Defs

/-!
# Ordered and Ordered-Topological Analogues of Local Homeomorphisms

This module formalizes Section 2.2 (`main.tex` lines 303–376) of
Kuznetsov Evgeny, *Étale algebras over finite Heyting algebras*, `arXiv:2410.23442v1`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Cancellation and principal-upset characterizations (`main.tex` lines 309, 318–326)**:
  cancellation of topological local homeomorphisms (`isLocalHomeomorph_of_comp`) alongside
  `IsStrictPMorphism.of_comp` from `Defs.lean`, and principal-upset characterizations of
  order-preserving maps (`monotone_iff_image_Ici_subset`), the back condition
  (`hasBackCondition_iff_Ici_subset_image`), and $p$-morphisms (`isPMorphism_iff_image_Ici_eq`,
  `IsPMorphism.image_Ici_eq`).
- **Upset-topology continuity and openness (`main.tex` lines 332–338, 349, 353)**:
  characterizations of
  `Monotone` and `HasBackCondition` as continuity (`continuous_upperSet_iff_monotone`) and
  openness (`isOpenMap_upperSet_iff_hasBackCondition`) with respect to Alexandroff upset
  topologies (`Topology.upperSet`), together with inverse/direct image upper-set characterizations
  (`monotone_iff_preimage_isUpperSet`, `hasBackCondition_iff_image_isUpperSet`,
  `isPMorphism_iff_monotone_and_image_isUpperSet`).
- **Sufficient local condition for strict $p$-morphisms (`main.tex` lines 341–356)**:
  maps admitting open upset neighborhoods on which the restriction is a homeomorphism for both the
  ordinary and upset subspace topologies are open, continuous, strict $p$-morphisms and local
  homeomorphisms (`isOpenMap_and_continuous_and_isStrictPMorphism_of_local_homeomorph`,
  `isLocalHomeomorph_and_isStrictPMorphism_of_local_homeomorph`).
- **Invertibility of strict $p$-morphisms on principal upsets (`main.tex` lines 363–368)**:
  for a continuous strict $p$-morphism $f : X' \to X$ between Esakia spaces, the restriction
  `restrictToImageIci f x` onto $f_*({\uparrow}x)$ is a continuous bijective $p$-morphism with
  continuous $p$-morphism inverse (`restrictToImageIci_continuous_bijective_isPMorphism_and_symm`),
  yielding the bundled Esakia isomorphism `IsStrictPMorphism.esakiaIsoIci` onto `Set.Ici (f x)`
  and section morphism `IsStrictPMorphism.sectionEsakiaHomIci : EsakiaHom (Set.Ici (f x)) X'`.
- **Local sections, finite Esakia spaces, and clopen upsets (`main.tex` lines 370–375)**:
  `IsLocalSection`, topological basis of local-section ranges for local homeomorphisms, discrete
  topology and clopen principal upsets on finite Priestley/Esakia spaces
  (`discreteTopology_of_finite_priestleySpace`, `isClopen_Ici_of_finite_priestleySpace`,
  `clopenUpperSetIci`), and decomposition of every clopen upset as a union of local-section images
  (`coe_clopenUpperSet_eq_biUnion_Ici`,
  `coe_clopenUpperSet_eq_biUnion_range_sectionEsakiaHomIci`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_23442

open scoped EsakiaIso Topology

/-! ### Cancellation and principal-upset characterizations of $p$-morphisms -/

/-- Cancellation property of local homeomorphisms: if $f : Y \to X$ and $f' : Y' \to X$ are local
homeomorphisms of topological spaces and $g : Y \to Y'$ is a continuous map satisfying
$f' \circ g = f$, then $g$ is a local homeomorphism. -/
theorem isLocalHomeomorph_of_comp {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] {f : Y → X} {f' : Y' → X} {g : Y → Y'} (hf : IsLocalHomeomorph f)
    (hf' : IsLocalHomeomorph f') (hg : Continuous g) (hcomp : ∀ y, f' (g y) = f y) :
    IsLocalHomeomorph g := by
  have heq : f' ∘ g = f := funext hcomp
  exact IsLocalHomeomorph.of_comp (heq.symm ▸ hf) hf' hg

section PreorderCharacterizations

variable {X' X : Type*} [Preorder X'] [Preorder X] {f : X' → X}

/-- A map $f : X' \to X$ between preordered sets is order-preserving if and only if
$f({\uparrow}x) \subseteq {\uparrow}f(x)$ for every $x \in X'$. -/
theorem monotone_iff_image_Ici_subset :
    Monotone f ↔ ∀ x : X', f '' Set.Ici x ⊆ Set.Ici (f x) :=
  ⟨fun hf _ _ ⟨_, hy, hfy⟩ ↦ hfy ▸ hf hy, fun h _ y hxy ↦ h _ ⟨y, hxy, rfl⟩⟩

/-- A map $f : X' \to X$ between preordered sets satisfies the back condition of a $p$-morphism if
and only if ${\uparrow}f(x) \subseteq f({\uparrow}x)$ for every $x \in X'$. -/
theorem hasBackCondition_iff_Ici_subset_image :
    HasBackCondition f ↔ ∀ x : X', Set.Ici (f x) ⊆ f '' Set.Ici x := by
  rw [hasBackCondition_iff]
  exact ⟨fun h _ _ hy ↦ h hy, fun h x _ hy ↦ h x hy⟩

/-- A map $f : X' \to X$ between preordered sets is a $p$-morphism if and only if
$f({\uparrow}x) = {\uparrow}f(x)$ for every $x \in X'$. -/
theorem isPMorphism_iff_image_Ici_eq :
    IsPMorphism f ↔ ∀ x : X', f '' Set.Ici x = Set.Ici (f x) := by
  rw [isPMorphism_iff, monotone_iff_image_Ici_subset, hasBackCondition_iff_Ici_subset_image,
    ← forall_and]
  exact forall_congr' fun _ ↦ Set.Subset.antisymm_iff.symm

/-- For any $p$-morphism $f : X' \to X$, the direct image of a principal upset ${\uparrow}x$ is the
principal upset ${\uparrow}f(x)$. -/
theorem IsPMorphism.image_Ici_eq (hf : IsPMorphism f) (x : X') :
    f '' Set.Ici x = Set.Ici (f x) :=
  isPMorphism_iff_image_Ici_eq.mp hf x

/-! ### Alexandroff upset topologies, monotonicity, and openness -/

/-- A map $f : X' \to X$ between preordered sets is order-preserving if and only if the preimage
$f^{-1}(V)$ of every upper set $V \subseteq X$ is an upper set in $X'$. -/
theorem monotone_iff_preimage_isUpperSet :
    Monotone f ↔ ∀ V : Set X, IsUpperSet V → IsUpperSet (f ⁻¹' V) :=
  ⟨fun hf _ hV ↦ hV.preimage hf,
    fun h x _ hxy ↦ h (Set.Ici (f x)) (IsUpperSet.Ici (f x)) hxy le_rfl⟩

/-- A map $f : X' \to X$ between preordered sets satisfies the back condition if and only if the
direct image $f(A)$ of every upper set $A \subseteq X'$ is an upper set in $X$. -/
theorem hasBackCondition_iff_image_isUpperSet :
    HasBackCondition f ↔ ∀ A : Set X', IsUpperSet A → IsUpperSet (f '' A) := by
  rw [hasBackCondition_iff_Ici_subset_image]
  refine ⟨fun h A hA ↦ ?_, fun h x _ hy ↦ h (Set.Ici x) (IsUpperSet.Ici x) hy ⟨x, le_rfl, rfl⟩⟩
  rintro _ y hle ⟨x, hxA, rfl⟩
  obtain ⟨x', hx', rfl⟩ := h x hle
  exact ⟨x', hA hx' hxA, rfl⟩

/-- A map $f : X' \to X$ between preordered sets is a $p$-morphism if and only if it is
order-preserving and sends upper sets to upper sets. -/
theorem isPMorphism_iff_monotone_and_image_isUpperSet :
    IsPMorphism f ↔ Monotone f ∧ ∀ A : Set X', IsUpperSet A → IsUpperSet (f '' A) := by
  rw [isPMorphism_iff, hasBackCondition_iff_image_isUpperSet]

/-- A map $f : X' \to X$ between preordered sets is continuous with respect to the Alexandroff
upset topologies if and only if it is order-preserving. -/
theorem continuous_upperSet_iff_monotone :
    @Continuous X' X (Topology.upperSet X') (Topology.upperSet X) f ↔ Monotone f := by
  let _ : TopologicalSpace X' := Topology.upperSet X'
  let _ : TopologicalSpace X := Topology.upperSet X
  rw [continuous_def, monotone_iff_preimage_isUpperSet]
  exact ⟨fun h V hV ↦ Topology.IsUpperSet.isOpen_iff_isUpperSet.mp
      (h V (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr hV)),
    fun h V hV ↦ Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr
      (h V (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hV))⟩

/-- A map $f : X' \to X$ between preordered sets is an open map with respect to the Alexandroff
upset topologies if and only if the back condition of a $p$-morphism holds. -/
theorem isOpenMap_upperSet_iff_hasBackCondition :
    @IsOpenMap X' X (Topology.upperSet X') (Topology.upperSet X) f ↔ HasBackCondition f := by
  let _ : TopologicalSpace X' := Topology.upperSet X'
  let _ : TopologicalSpace X := Topology.upperSet X
  rw [IsOpenMap, hasBackCondition_iff_image_isUpperSet]
  exact ⟨fun h A hA ↦ Topology.IsUpperSet.isOpen_iff_isUpperSet.mp
      (h A (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr hA)),
    fun h A hA ↦ Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr
      (h A (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hA))⟩

end PreorderCharacterizations

private theorem isOpen_upperSet_iff {X : Type*} [Preorder X] {s : Set X} :
    @IsOpen X (Topology.upperSet X) s ↔ IsUpperSet s := by
  let _ : TopologicalSpace X := Topology.upperSet X
  exact Topology.IsUpperSet.isOpen_iff_isUpperSet

/-- On any subset $U$ of a preordered set $X$, the subspace topology induced by the Alexandroff
upset topology `Topology.upperSet X` coincides with `Topology.upperSet U`. -/
theorem instTopologicalSpaceSubtype_upperSet_eq {X : Type*} [Preorder X] (U : Set X) :
    @instTopologicalSpaceSubtype X (· ∈ U) (Topology.upperSet X) = Topology.upperSet U := by
  ext W
  rw [isOpen_upperSet_iff]
  let _ : TopologicalSpace X := Topology.upperSet X
  rw [isOpen_induced_iff]
  refine ⟨fun ⟨O, hO, hWO⟩ u₁ u₂ hle hu₁ ↦ ?_, fun hW ↦ ?_⟩
  · rw [← hWO] at hu₁ ⊢
    exact (isOpen_upperSet_iff.mp hO) hle hu₁
  · refine ⟨{y : X | ∃ u ∈ W, u.1 ≤ y},
      isOpen_upperSet_iff.mpr fun y z hyz ⟨u, huW, huy⟩ ↦ ⟨u, huW, huy.trans hyz⟩, ?_⟩
    ext v
    exact ⟨fun ⟨u, huW, huv⟩ ↦ hW huv huW, fun hvW ↦ ⟨v, hvW, le_rfl⟩⟩

/-! ### Sufficient local condition for open continuous strict $p$-morphisms -/

private theorem isLocalHomeomorph_and_open_continuous_of_local_restrict
    {X' X : Type*} [TopologicalSpace X'] [TopologicalSpace X] {f : X' → X}
    (h : ∀ x : X', ∃ U : Set X', x ∈ U ∧ IsOpen U ∧ IsOpen (f '' U) ∧
      IsHomeomorph (Set.MapsTo.restrict f U (f '' U) (Set.mapsTo_image f U))) :
    IsLocalHomeomorph f ∧ IsOpenMap f ∧ Continuous f := by
  have hloc : IsLocalHomeomorph f := by
    rw [isLocalHomeomorph_iff_exists_open_homeomorph]
    intro x
    obtain ⟨U, hxU, hU, hfU, hhomeo⟩ := h x
    exact ⟨U, hxU, hU, hfU, hhomeo.homeomorph _, fun _ ↦ rfl⟩
  have hcont : Continuous f := by
    rw [continuous_def]
    intro V hV
    rw [isOpen_iff_forall_mem_open]
    intro x hxV
    obtain ⟨U, hxU, hU, _, hhomeo⟩ := h x
    let res := Set.MapsTo.restrict f U (f '' U) (Set.mapsTo_image f U)
    have hW_open : IsOpen (res ⁻¹' (Subtype.val ⁻¹' V)) :=
      (hV.preimage continuous_subtype_val).preimage hhomeo.continuous
    have himg_open : IsOpen (Subtype.val '' (res ⁻¹' (Subtype.val ⁻¹' V))) :=
      hU.isOpenMap_subtype_val _ hW_open
    have himg_eq : Subtype.val '' (res ⁻¹' (Subtype.val ⁻¹' V)) = f ⁻¹' V ∩ U := by
      ext z
      exact ⟨fun ⟨u, hu, hzu⟩ ↦ hzu ▸ ⟨hu, u.2⟩, fun ⟨hzV, hzU⟩ ↦ ⟨⟨z, hzU⟩, hzV, rfl⟩⟩
    exact ⟨f ⁻¹' V ∩ U, Set.inter_subset_left, himg_eq ▸ himg_open, hxV, hxU⟩
  have hopen : IsOpenMap f := by
    intro A hA
    have hcov : f '' A = ⋃ (x : X') (_ : x ∈ A), f '' ((h x).choose ∩ A) := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨x, hxA, hfx⟩ ↦ ⟨x, hxA, x, ⟨(h x).choose_spec.1, hxA⟩, hfx⟩,
        fun ⟨_, _, z, ⟨_, hzA⟩, hfz⟩ ↦ ⟨z, hzA, hfz⟩⟩
    rw [hcov]
    refine isOpen_biUnion fun x _ ↦ ?_
    let U := (h x).choose
    obtain ⟨_, hU, hfU, hhomeo⟩ := (h x).choose_spec
    let res := Set.MapsTo.restrict f U (f '' U) (Set.mapsTo_image f U)
    have himg_open : IsOpen (Subtype.val '' (res '' (Subtype.val ⁻¹' A))) :=
      hfU.isOpenMap_subtype_val _ (hhomeo.isOpenMap _ (hA.preimage continuous_subtype_val))
    have himg_eq : Subtype.val '' (res '' (Subtype.val ⁻¹' A)) = f '' (U ∩ A) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      exact ⟨fun ⟨_, ⟨u, huA, hres⟩, hval⟩ ↦ hval ▸ hres ▸ ⟨u.1, ⟨u.2, huA⟩, rfl⟩,
        fun ⟨z, ⟨hzU, hzA⟩, hfz⟩ ↦ ⟨res ⟨z, hzU⟩, ⟨⟨z, hzU⟩, hzA, rfl⟩, hfz⟩⟩
    exact himg_eq ▸ himg_open
  exact ⟨hloc, hopen, hcont⟩

/-- If every $x \in X'$ has an open upset neighborhood $U$ such that $f(U)$ is an open upset and
the restriction $f|_U : U \to f(U)$ is a homeomorphism with respect to both the ordinary subspace
topologies and the induced Alexandroff upset subspace topologies, then $f$ is an open, continuous,
strict $p$-morphism. -/
theorem isOpenMap_and_continuous_and_isStrictPMorphism_of_local_homeomorph
    {X' X : Type*} [PartialOrder X'] [TopologicalSpace X'] [PartialOrder X] [TopologicalSpace X]
    {f : X' → X}
    (h : ∀ x : X', ∃ U : Set X', x ∈ U ∧ IsOpen U ∧ IsUpperSet U ∧
      IsOpen (f '' U) ∧ IsUpperSet (f '' U) ∧
      IsHomeomorph (Set.MapsTo.restrict f U (f '' U) (Set.mapsTo_image f U)) ∧
      @IsHomeomorph U (f '' U)
        (@instTopologicalSpaceSubtype X' (· ∈ U) (Topology.upperSet X'))
        (@instTopologicalSpaceSubtype X (· ∈ f '' U) (Topology.upperSet X))
        (Set.MapsTo.restrict f U (f '' U) (Set.mapsTo_image f U))) :
    IsOpenMap f ∧ Continuous f ∧ IsStrictPMorphism f := by
  have h_ord := isLocalHomeomorph_and_open_continuous_of_local_restrict fun x ↦ by
    obtain ⟨U, hxU, hU, _, hfU, _, hhomeo, _⟩ := h x
    exact ⟨U, hxU, hU, hfU, hhomeo⟩
  have h_up : @IsLocalHomeomorph X' X (Topology.upperSet X') (Topology.upperSet X) f ∧
      @IsOpenMap X' X (Topology.upperSet X') (Topology.upperSet X) f ∧
      @Continuous X' X (Topology.upperSet X') (Topology.upperSet X) f := by
    refine @isLocalHomeomorph_and_open_continuous_of_local_restrict X' X
      (Topology.upperSet X') (Topology.upperSet X) f fun x ↦ ?_
    obtain ⟨U, hxU, _, hU_up, _, hfU_up, _, hhomeo_up⟩ := h x
    exact ⟨U, hxU, isOpen_upperSet_iff.mpr hU_up, isOpen_upperSet_iff.mpr hfU_up, hhomeo_up⟩
  have hpm : IsPMorphism f := isPMorphism_iff.mpr
    ⟨continuous_upperSet_iff_monotone.mp h_up.2.2,
      isOpenMap_upperSet_iff_hasBackCondition.mp h_up.2.1⟩
  have hstrict : IsStrictPMorphism f := by
    rw [isStrictPMorphism_iff_isPMorphism_and_injOn_Ici]
    refine ⟨hpm, fun x y₁ hy₁ y₂ hy₂ heq ↦ ?_⟩
    obtain ⟨U, hxU, _, hU_up, _, _, hhomeo, _⟩ := h x
    have hres_eq : Set.MapsTo.restrict f U (f '' U) (Set.mapsTo_image f U) ⟨y₁, hU_up hy₁ hxU⟩ =
        Set.MapsTo.restrict f U (f '' U) (Set.mapsTo_image f U) ⟨y₂, hU_up hy₂ hxU⟩ :=
      Subtype.ext heq
    exact congrArg Subtype.val (hhomeo.bijective.1 hres_eq)
  exact ⟨h_ord.2.1, h_ord.2.2, hstrict⟩

/-- Under the local ordinary-and-upset homeomorphism hypothesis on open upset neighborhoods, $f$ is
both a topological local homeomorphism and a strict $p$-morphism. -/
theorem isLocalHomeomorph_and_isStrictPMorphism_of_local_homeomorph
    {X' X : Type*} [PartialOrder X'] [TopologicalSpace X'] [PartialOrder X] [TopologicalSpace X]
    {f : X' → X}
    (h : ∀ x : X', ∃ U : Set X', x ∈ U ∧ IsOpen U ∧ IsUpperSet U ∧
      IsOpen (f '' U) ∧ IsUpperSet (f '' U) ∧
      IsHomeomorph (Set.MapsTo.restrict f U (f '' U) (Set.mapsTo_image f U)) ∧
      @IsHomeomorph U (f '' U)
        (@instTopologicalSpaceSubtype X' (· ∈ U) (Topology.upperSet X'))
        (@instTopologicalSpaceSubtype X (· ∈ f '' U) (Topology.upperSet X))
        (Set.MapsTo.restrict f U (f '' U) (Set.mapsTo_image f U))) :
    IsLocalHomeomorph f ∧ IsStrictPMorphism f :=
  ⟨(isLocalHomeomorph_and_open_continuous_of_local_restrict fun x ↦
      let ⟨U, hxU, hU, _, hfU, _, hhomeo, _⟩ := h x
      ⟨U, hxU, hU, hfU, hhomeo⟩).1,
    (isOpenMap_and_continuous_and_isStrictPMorphism_of_local_homeomorph h).2.2⟩

/-! ### Invertibility of continuous strict $p$-morphisms on principal upsets -/

/-- Restriction $f|_{{\uparrow}x} : {\uparrow}x \to f({\uparrow}x)$ of $f : X' \to X$ to the
principal upset ${\uparrow}x$ and its direct image. -/
def restrictToImageIci {X' X : Type*} [Preorder X'] (f : X' → X) (x : X') :
    Set.Ici x → f '' Set.Ici x :=
  Set.MapsTo.restrict f (Set.Ici x) (f '' Set.Ici x) (Set.mapsTo_image f (Set.Ici x))

theorem restrictToImageIci_def {X' X : Type*} [Preorder X'] (f : X' → X) (x : X') :
    restrictToImageIci f x =
      Set.MapsTo.restrict f (Set.Ici x) (f '' Set.Ici x) (Set.mapsTo_image f (Set.Ici x)) := by rfl
@[simp, grind =] theorem coe_restrictToImageIci_apply {X' X : Type*} [Preorder X']
    (f : X' → X) (x : X') (u : Set.Ici x) :
    (restrictToImageIci f x u : X) = f u.1 := by rfl

/-- Continuity of $f|_{{\uparrow}x} : {\uparrow}x \to f({\uparrow}x)$ for continuous $f$. -/
theorem continuous_restrictToImageIci {X' X : Type*} [Preorder X'] [TopologicalSpace X']
    [TopologicalSpace X] {f : X' → X} (hf_cont : Continuous f) (x : X') :
    Continuous (restrictToImageIci f x) :=
  hf_cont.continuousOn.mapsToRestrict (Set.mapsTo_image f (Set.Ici x))

/-- Bijectivity of $f|_{{\uparrow}x} : {\uparrow}x \to f({\uparrow}x)$ for a strict
$p$-morphism $f$. -/
theorem bijective_restrictToImageIci {X' X : Type*} [Preorder X'] [Preorder X]
    {f : X' → X} (hf : IsStrictPMorphism f) (x : X') :
    Function.Bijective (restrictToImageIci f x) :=
  ⟨fun u₁ u₂ heq ↦ Subtype.ext (hf.eq_of_le_of_map_eq u₁.2 u₂.2 (congrArg Subtype.val heq)),
    fun ⟨_, z, hz, hfz⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext hfz⟩⟩

/-- For a $p$-morphism $f : X' \to X$, the restriction $f|_{{\uparrow}x} : {\uparrow}x \to
f({\uparrow}x)$ is a $p$-morphism. -/
theorem isPMorphism_restrictToImageIci {X' X : Type*} [Preorder X'] [Preorder X]
    {f : X' → X} (hf : IsPMorphism f) (x : X') :
    IsPMorphism (restrictToImageIci f x) := by
  rw [isPMorphism_iff, hasBackCondition_iff]
  refine ⟨fun _ _ h ↦ hf.monotone h, fun u _ huv ↦ ?_⟩
  obtain ⟨z, huz, hfz⟩ := hasBackCondition_iff.mp hf.hasBackCondition huv
  exact ⟨⟨z, u.2.trans huz⟩, huz, Subtype.ext hfz⟩

/-- For a strict $p$-morphism $f : X' \to X$, the inverse of $f|_{{\uparrow}x} : {\uparrow}x \to
f({\uparrow}x)$ is a $p$-morphism. -/
theorem isPMorphism_symm_restrictToImageIci {X' X : Type*} [Preorder X'] [Preorder X]
    {f : X' → X} (hf : IsStrictPMorphism f) (x : X') :
    IsPMorphism (Equiv.ofBijective (restrictToImageIci f x)
      (bijective_restrictToImageIci hf x)).symm := by
  let e := Equiv.ofBijective (restrictToImageIci f x) (bijective_restrictToImageIci hf x)
  have hpm : IsPMorphism e := isPMorphism_restrictToImageIci hf.isPMorphism x
  rw [isPMorphism_iff, hasBackCondition_iff]
  refine ⟨fun v₁ v₂ hv ↦ ?_, fun v u hvu ↦ ⟨e u, ?_, e.symm_apply_apply u⟩⟩
  · have hle : e (e.symm v₁) ≤ e (e.symm v₂) := by simpa [e.apply_symm_apply] using hv
    obtain ⟨u', hu', heu'⟩ := hasBackCondition_iff.mp hpm.hasBackCondition hle
    exact (e.injective heu') ▸ hu'
  · exact (e.apply_symm_apply v).symm.trans_le (hpm.monotone hvu)

/-- For a continuous strict $p$-morphism $f : X' \to X$ between compact Priestley/Esakia spaces,
the inverse of $f|_{{\uparrow}x} : {\uparrow}x \to f({\uparrow}x)$ is continuous. -/
theorem continuous_symm_restrictToImageIci {X' X : Type*} [PartialOrder X'] [TopologicalSpace X']
    [CompactSpace X'] [PriestleySpace X'] [PartialOrder X] [TopologicalSpace X] [PriestleySpace X]
    {f : X' → X} (hf_cont : Continuous f) (hf : IsStrictPMorphism f) (x : X') :
    Continuous (Equiv.ofBijective (restrictToImageIci f x)
      (bijective_restrictToImageIci hf x)).symm := by
  have : CompactSpace (Set.Ici x) :=
    isCompact_iff_compactSpace.mp (isClosed_principalUpset_and_principalDownset x).1.isCompact
  exact ((continuous_symm_tfae_of_bijective (bijective_restrictToImageIci hf x)).out 3 1).mp
    (isClosedMap_of_continuous_compact_t2 (continuous_restrictToImageIci hf_cont x))

/-- If $f : X' \to X$ is a continuous strict $p$-morphism between Esakia spaces, then for every
$x \in X'$ the restriction $f|_{{\uparrow}x} : {\uparrow}x \to f({\uparrow}x)$ is a continuous
bijective $p$-morphism whose inverse $f|_{{\uparrow}x}^{-1}$ is also a continuous $p$-morphism. -/
theorem restrictToImageIci_continuous_bijective_isPMorphism_and_symm
    {X' X : Type*} [PartialOrder X'] [TopologicalSpace X'] [CompactSpace X'] [EsakiaSpace X']
    [PartialOrder X] [TopologicalSpace X] [EsakiaSpace X]
    {f : X' → X} (hf_cont : Continuous f) (hf : IsStrictPMorphism f) (x : X') :
    Continuous (restrictToImageIci f x) ∧
      ∃ hbij : Function.Bijective (restrictToImageIci f x),
        IsPMorphism (restrictToImageIci f x) ∧
          Continuous (Equiv.ofBijective (restrictToImageIci f x) hbij).symm ∧
          IsPMorphism (Equiv.ofBijective (restrictToImageIci f x) hbij).symm :=
  ⟨continuous_restrictToImageIci hf_cont x, bijective_restrictToImageIci hf x,
    isPMorphism_restrictToImageIci hf.isPMorphism x,
    continuous_symm_restrictToImageIci hf_cont hf x,
    isPMorphism_symm_restrictToImageIci hf x⟩

/-! ### Bundled Esakia isomorphism and section morphism on principal upsets -/

/-- Restriction of a continuous $p$-morphism $f : X' \to X$ to a bundled `EsakiaHom` from
${\uparrow}x$ to ${\uparrow}f(x)$. -/
def IsPMorphism.restrictEsakiaHomIci {X' X : Type*} [Preorder X'] [TopologicalSpace X']
    [Preorder X] [TopologicalSpace X] {f : X' → X} (hf_cont : Continuous f) (hf : IsPMorphism f)
    (x : X') : EsakiaHom (Set.Ici x) (Set.Ici (f x)) where
  toFun u := ⟨f u.1, hf.monotone u.2⟩
  monotone' _ _ h := hf.monotone h
  continuous_toFun := Continuous.subtype_mk (hf_cont.comp continuous_subtype_val) _
  exists_map_eq_of_map_le' {u _} h := by
    obtain ⟨z, huz, hfz⟩ := hasBackCondition_iff.mp hf.hasBackCondition h
    exact ⟨⟨z, u.2.trans huz⟩, huz, Subtype.ext hfz⟩

theorem IsPMorphism.restrictEsakiaHomIci_def {X' X : Type*} [Preorder X'] [TopologicalSpace X']
    [Preorder X] [TopologicalSpace X] {f : X' → X} (hf_cont : Continuous f) (hf : IsPMorphism f)
    (x : X') :
    ⇑(hf.restrictEsakiaHomIci hf_cont x) = fun u : Set.Ici x ↦ ⟨f u.1, hf.monotone u.2⟩ := by rfl
@[simp, grind =] theorem coe_restrictEsakiaHomIci_apply {X' X : Type*} [Preorder X']
    [TopologicalSpace X'] [Preorder X] [TopologicalSpace X] {f : X' → X} (hf_cont : Continuous f)
    (hf : IsPMorphism f) (x : X') (u : Set.Ici x) :
    (hf.restrictEsakiaHomIci hf_cont x u : X) = f u.1 := by rfl

/-- For a continuous strict $p$-morphism $f : X' \to X$, the restricted `EsakiaHom` from
${\uparrow}x$ to ${\uparrow}f(x)$ is bijective. -/
theorem IsStrictPMorphism.bijective_restrictEsakiaHomIci {X' X : Type*} [Preorder X']
    [TopologicalSpace X'] [Preorder X] [TopologicalSpace X] {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') :
    Function.Bijective (hf.isPMorphism.restrictEsakiaHomIci hf_cont x) := by
  refine ⟨fun u₁ u₂ heq ↦ Subtype.ext (hf.eq_of_le_of_map_eq u₁.2 u₂.2 (congrArg Subtype.val heq)),
    fun v ↦ ?_⟩
  obtain ⟨z, hxz, hfz⟩ := hasBackCondition_iff.mp hf.isPMorphism.hasBackCondition v.2
  exact ⟨⟨z, hxz⟩, Subtype.ext hfz⟩

section PrincipalUpsetSectionAPI

variable {X' X : Type*} [PartialOrder X'] [TopologicalSpace X'] [CompactSpace X']
  [PriestleySpace X'] [PartialOrder X] [TopologicalSpace X] [PriestleySpace X]

/-- Bundled Esakia isomorphism ${\uparrow}x \simeq_{\mathrm{e}} {\uparrow}f(x)$ induced by a
continuous strict $p$-morphism $f : X' \to X$. -/
noncomputable def IsStrictPMorphism.esakiaIsoIci {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') : Set.Ici x ≃ₑ Set.Ici (f x) :=
  have : CompactSpace (Set.Ici x) :=
    isCompact_iff_compactSpace.mp (isClosed_principalUpset_and_principalDownset x).1.isCompact
  (hf.isPMorphism.restrictEsakiaHomIci hf_cont x).esakiaIsoOfBijective
    (hf.bijective_restrictEsakiaHomIci hf_cont x)

theorem IsStrictPMorphism.esakiaIsoIci_def {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') :
    IsStrictPMorphism.esakiaIsoIci hf_cont hf x =
      (let _ : CompactSpace (Set.Ici x) :=
        isCompact_iff_compactSpace.mp (isClosed_principalUpset_and_principalDownset x).1.isCompact
      (hf.isPMorphism.restrictEsakiaHomIci hf_cont x).esakiaIsoOfBijective
        (hf.bijective_restrictEsakiaHomIci hf_cont x)) := by rfl
@[simp, grind =] theorem coe_esakiaIsoIci_apply {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') (u : Set.Ici x) :
    ((hf.esakiaIsoIci hf_cont x u) : X) = f u.1 := by rfl

/-- Applying $f$ to the inverse of `IsStrictPMorphism.esakiaIsoIci` recovers the input element. -/
theorem f_coe_esakiaIsoIci_symm_apply {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') (v : Set.Ici (f x)) :
    f ((hf.esakiaIsoIci hf_cont x).symm v).1 = v.1 :=
  (coe_esakiaIsoIci_apply hf_cont hf x ((hf.esakiaIsoIci hf_cont x).symm v)).symm.trans
    (congrArg Subtype.val ((hf.esakiaIsoIci hf_cont x).apply_symm_apply v))

@[simp] theorem coe_esakiaIsoIci_symm_eq_iff {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') (v : Set.Ici (f x)) (z : X') :
    ((hf.esakiaIsoIci hf_cont x).symm v).1 = z ↔ x ≤ z ∧ f z = v.1 := by
  refine ⟨fun h ↦ h ▸ ⟨((hf.esakiaIsoIci hf_cont x).symm v).2,
    f_coe_esakiaIsoIci_symm_apply hf_cont hf x v⟩, fun ⟨hxz, hfz⟩ ↦ ?_⟩
  have hv : hf.esakiaIsoIci hf_cont x ⟨z, hxz⟩ = v := Subtype.ext hfz
  rw [← hv, EsakiaIso.symm_apply_apply]

/-- Bundled Esakia section morphism ${\uparrow}f(x) \to X'$ sending $v \ge f(x)$ to the unique
$z \ge x$ with $f(z) = v$. -/
noncomputable def IsStrictPMorphism.sectionEsakiaHomIci {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') : EsakiaHom (Set.Ici (f x)) X' :=
  (EsakiaHom.subtypeOfIsUpperSet (IsUpperSet.Ici x)).comp
    (hf.esakiaIsoIci hf_cont x).symm.toEsakiaHom

theorem IsStrictPMorphism.sectionEsakiaHomIci_def {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') :
    IsStrictPMorphism.sectionEsakiaHomIci hf_cont hf x =
      (EsakiaHom.subtypeOfIsUpperSet (IsUpperSet.Ici x)).comp
        (hf.esakiaIsoIci hf_cont x).symm.toEsakiaHom := by rfl
theorem sectionEsakiaHomIci_apply_eq_coe_symm {f : X' → X}
    (hf_cont : Continuous f) (hf : IsStrictPMorphism f) (x : X') (v : Set.Ici (f x)) :
    hf.sectionEsakiaHomIci hf_cont x v = ((hf.esakiaIsoIci hf_cont x).symm v).1 := by rfl
@[simp] theorem le_sectionEsakiaHomIci {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') (v : Set.Ici (f x)) :
    x ≤ hf.sectionEsakiaHomIci hf_cont x v :=
  ((hf.esakiaIsoIci hf_cont x).symm v).2

/-- Applying $f$ after `IsStrictPMorphism.sectionEsakiaHomIci` at $x$ yields the subtype value. -/
theorem f_sectionEsakiaHomIci_apply {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') (v : Set.Ici (f x)) :
    f (hf.sectionEsakiaHomIci hf_cont x v) = v.1 :=
  f_coe_esakiaIsoIci_symm_apply hf_cont hf x v

@[simp, grind =] theorem apply_sectionEsakiaHomIci_of_esakiaHom (g : EsakiaHom X' X)
    (hg : IsStrictPMorphism g) (x : X') (v : Set.Ici (g x)) :
    g (hg.sectionEsakiaHomIci (map_continuous g) x v) = v.1 :=
  f_sectionEsakiaHomIci_apply (map_continuous g) hg x v

@[simp, grind =] theorem sectionEsakiaHomIci_self {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') :
    hf.sectionEsakiaHomIci hf_cont x ⟨f x, le_rfl⟩ = x :=
  (coe_esakiaIsoIci_symm_eq_iff hf_cont hf x ⟨f x, le_rfl⟩ x).mpr ⟨le_rfl, rfl⟩
@[simp] theorem sectionEsakiaHomIci_eq_iff {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') (v : Set.Ici (f x)) (z : X') :
    hf.sectionEsakiaHomIci hf_cont x v = z ↔ x ≤ z ∧ f z = v.1 :=
  coe_esakiaIsoIci_symm_eq_iff hf_cont hf x v z

end PrincipalUpsetSectionAPI

/-! ### Local sections, finite Esakia spaces, and clopen-upset decomposition -/

/-- A function $s : U \to X'$ is a local section of $f : X' \to X$ over $U \subseteq X$ if
$f(s(u)) = u$ for every $u \in U$ (i.e. $f \circ s = \mathrm{id}_U$). -/
def IsLocalSection {X' X : Type*} (f : X' → X) (U : Set X) (s : U → X') : Prop :=
  ∀ u : U, f (s u) = u.1

theorem isLocalSection_def {X' X : Type*} (f : X' → X) (U : Set X) (s : U → X') :
    IsLocalSection f U s = ∀ u : U, f (s u) = u.1 := by rfl
@[simp, grind =] theorem isLocalSection_iff {X' X : Type*} {f : X' → X} {U : Set X} {s : U → X'} :
    IsLocalSection f U s ↔ ∀ u : U, f (s u) = u.1 := by rfl

/-- For any topological local homeomorphism $f : X' \to X$, the images $s(U)$ of continuous local
sections $s : U \to X'$ over open subsets $U \subseteq X$ form a topological basis of $X'$. -/
theorem isTopologicalBasis_range_localSection {X' X : Type*}
    [TopologicalSpace X'] [TopologicalSpace X] {f : X' → X} (hf : IsLocalHomeomorph f) :
    TopologicalSpace.IsTopologicalBasis
      {W : Set X' | ∃ U : Set X, IsOpen U ∧ ∃ s : U → X',
        Continuous s ∧ IsLocalSection f U s ∧ Set.range s = W} := by
  convert hf.isTopologicalBasis using 1
  ext W
  exact ⟨fun ⟨U, hU, s, hs_cont, hs_sec, hs_rng⟩ ↦ ⟨U, hU, ⟨s, hs_cont⟩, funext hs_sec, hs_rng⟩,
    fun ⟨U, hU, s, hs_sec, hs_rng⟩ ↦ ⟨U, hU, s, s.continuous, congrFun hs_sec, hs_rng⟩⟩

/-- Every open subset of the domain $X'$ of a local homeomorphism $f : X' \to X$ is a union of
images of continuous local sections of $f$ over open subsets of $X$. -/
theorem isOpen_eq_sUnion_range_localSection {X' X : Type*}
    [TopologicalSpace X'] [TopologicalSpace X] {f : X' → X} (hf : IsLocalHomeomorph f)
    {O : Set X'} (hO : IsOpen O) :
    ∃ S ⊆ {W : Set X' | ∃ U : Set X, IsOpen U ∧ ∃ s : U → X',
      Continuous s ∧ IsLocalSection f U s ∧ Set.range s = W}, O = ⋃₀ S :=
  (isTopologicalBasis_range_localSection hf).open_eq_sUnion hO

/-- For a strict $p$-morphism $f : X' \to X$, the inverse of $f|_{{\uparrow}x} : {\uparrow}x \to
f({\uparrow}x)$ composed with the subtype inclusion ${\uparrow}x \hookrightarrow X'$ is a local
section of $f$ over $f({\uparrow}x)$. -/
theorem isLocalSection_symm_restrictToImageIci {X' X : Type*} [Preorder X'] [Preorder X]
    {f : X' → X} (hf : IsStrictPMorphism f) (x : X') :
    IsLocalSection f (f '' Set.Ici x)
      (Subtype.val ∘ (Equiv.ofBijective (restrictToImageIci f x)
        (bijective_restrictToImageIci hf x)).symm) := by
  rw [isLocalSection_iff]
  intro u
  let e := Equiv.ofBijective (restrictToImageIci f x) (bijective_restrictToImageIci hf x)
  exact congrArg Subtype.val (e.apply_symm_apply u)

section SectionLocalProperties

variable {X' X : Type*} [PartialOrder X'] [TopologicalSpace X'] [CompactSpace X']
  [PriestleySpace X'] [PartialOrder X] [TopologicalSpace X] [PriestleySpace X]

/-- `IsStrictPMorphism.sectionEsakiaHomIci` is a local section of $f$ over ${\uparrow}f(x)$. -/
theorem isLocalSection_sectionEsakiaHomIci {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') :
    IsLocalSection f (Set.Ici (f x)) (hf.sectionEsakiaHomIci hf_cont x) :=
  isLocalSection_iff.mpr fun v ↦ f_sectionEsakiaHomIci_apply hf_cont hf x v

/-- `IsStrictPMorphism.sectionEsakiaHomIci` is continuous. -/
theorem continuous_sectionEsakiaHomIci {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') :
    Continuous (hf.sectionEsakiaHomIci hf_cont x) :=
  map_continuous (hf.sectionEsakiaHomIci hf_cont x)

/-- The range of the principal-upset local section `IsStrictPMorphism.sectionEsakiaHomIci` at $x$
is the principal upset ${\uparrow}x$. -/
@[simp, grind =] theorem range_sectionEsakiaHomIci {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (x : X') :
    Set.range (hf.sectionEsakiaHomIci hf_cont x) = Set.Ici x := by
  ext z
  simp only [Set.mem_range, Set.mem_Ici, sectionEsakiaHomIci_eq_iff]
  exact ⟨fun ⟨_, hxz, _⟩ ↦ hxz, fun hxz ↦ ⟨⟨f z, hf.monotone hxz⟩, hxz, rfl⟩⟩

end SectionLocalProperties

/-- Every finite partially ordered Priestley space (and in particular every finite Esakia space)
has the discrete topology. -/
theorem discreteTopology_of_finite_priestleySpace {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [PriestleySpace X] [Finite X] : DiscreteTopology X :=
  Finite.instDiscreteTopology

/-- In a finite partially ordered Priestley space (and in particular in any finite Esakia space),
every principal upset ${\uparrow}x$ is clopen. -/
theorem isClopen_Ici_of_finite_priestleySpace {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [PriestleySpace X] [Finite X] (x : X) : IsClopen (Set.Ici x) := by
  have := discreteTopology_of_finite_priestleySpace (X := X)
  exact isClopen_discrete (Set.Ici x)

/-- Bundled clopen principal upset ${\uparrow}x \in \mathrm{ClopenUpperSet}(X)$ in a finite
partially ordered Priestley/Esakia space. -/
def clopenUpperSetIci {X : Type*} [PartialOrder X] [TopologicalSpace X] [PriestleySpace X]
    [Finite X] (x : X) : ClopenUpperSet X :=
  ⟨⟨Set.Ici x, isClopen_Ici_of_finite_priestleySpace x⟩, IsUpperSet.Ici x⟩

theorem clopenUpperSetIci_def {X : Type*} [PartialOrder X] [TopologicalSpace X] [PriestleySpace X]
    [Finite X] (x : X) :
    clopenUpperSetIci x =
      ⟨⟨Set.Ici x, isClopen_Ici_of_finite_priestleySpace x⟩, IsUpperSet.Ici x⟩ := by rfl
@[simp, grind =] theorem coe_clopenUpperSetIci {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [PriestleySpace X] [Finite X] (x : X) :
    (clopenUpperSetIci x : Set X) = Set.Ici x := by rfl

/-- Every clopen upset $C$ in a preordered topological space is the union of the principal upsets
${\uparrow}c$ of its elements $c \in C$. -/
theorem coe_clopenUpperSet_eq_biUnion_Ici {X : Type*} [Preorder X] [TopologicalSpace X]
    (C : ClopenUpperSet X) :
    (C : Set X) = ⋃ c ∈ (C : Set X), Set.Ici c := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ici, exists_prop]
  exact ⟨fun hx ↦ ⟨x, hx, le_rfl⟩, fun ⟨c, hc, hcx⟩ ↦ C.upper hcx hc⟩

/-- For a continuous strict $p$-morphism $f : X' \to X$ between compact Priestley/Esakia spaces,
every clopen upset $C$ of $X'$ is the union of the ranges of the principal-upset local sections
`hf.sectionEsakiaHomIci hf_cont c` over $c \in C$. -/
theorem coe_clopenUpperSet_eq_biUnion_range_sectionEsakiaHomIci {X' X : Type*} [PartialOrder X']
    [TopologicalSpace X'] [CompactSpace X'] [PriestleySpace X'] [PartialOrder X]
    [TopologicalSpace X] [PriestleySpace X] {f : X' → X} (hf_cont : Continuous f)
    (hf : IsStrictPMorphism f) (C : ClopenUpperSet X') :
    (C : Set X') = ⋃ c ∈ (C : Set X'), Set.range (hf.sectionEsakiaHomIci hf_cont c) := by
  simpa only [range_sectionEsakiaHomIci] using coe_clopenUpperSet_eq_biUnion_Ici C

end Papers.arxiv_2410_23442
