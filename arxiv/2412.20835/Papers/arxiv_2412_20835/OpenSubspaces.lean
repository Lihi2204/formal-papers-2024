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
# Complete Open Subspaces and the Cover Space of Nonzero Reals

This module formalizes the complete open-subspace cover structure `(S, precoverClosure B_S)` on an
open subset `S` of a cover space `X`, proves that its cover neighborhoods coincide with ambient
cover neighborhoods in `X`, establishes separatedness and completeness of
`(S, precoverClosure B_S)` whenever `X` is separated or complete, defines the cover space
`RealNonzero` of nonzero real numbers, and proves that the naive induced subtype cover structure
on `{x : ℝ // x ≠ 0}` is dense in `ℝ`, incomplete, and fails to make inversion a cover map under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.20835».IteratedCoverRatherBelow`: `n`-step iterated rather-below chains
  $V \prec_X V_1 \prec_X \dots \prec_X V_n \prec_X S$ in a precover space `X`.
- `Papers.«arxiv-2412.20835».openSubspaceSubbase`: the open-subspace subbase $\mathcal{B}_S$ on a
  subset `S` of a cover space `X`.
- `Papers.«arxiv-2412.20835».CoverSpace.openSubspace`,
  `Papers.«arxiv-2412.20835».OpenSubspaceCover`: the refined cover space structure
  $(S, \overline{\mathcal{B}_S})$ on an open subset `S : Set X` and its canonical type wrapper.
- `Papers.«arxiv-2412.20835».isCoverNhds_openSubspace_iff`,
  `Papers.«arxiv-2412.20835».CoverSpace.toTopologicalSpace_openSubspace`: characterization of
  cover neighborhoods in `CoverSpace.openSubspace hS` and agreement of its induced topology with
  the subspace topology from `CoverSpace.toTopologicalSpace X`.
- `Papers.«arxiv-2412.20835».isSeparatedCover_openSubspace`,
  `Papers.«arxiv-2412.20835».isCompleteCover_openSubspace`: separatedness and completeness of
  `CoverSpace.openSubspace hS` when `X` is separated or complete.
- `Papers.«arxiv-2412.20835».RealNonzero`: the cover space $\mathbb{R}_*$ of nonzero real numbers
  equipped with `CoverSpace.openSubspace isCoverOpen_setOf_ne_zero`.
- `Papers.«arxiv-2412.20835».isDenseCoverEmbedding_subtypeVal_ne_zero`,
  `Papers.«arxiv-2412.20835».not_isCompleteCover_subtype_ne_zero`,
  `Papers.«arxiv-2412.20835».not_isCoverMap_inv_to_real_subtype_ne_zero`: proof that the induced
  subtype cover space `{x : ℝ // x ≠ 0}` is densely embedded in `ℝ`, incomplete, and does not
  admit inversion as a cover map.

## Source correspondence

Corresponds to the open-subspace part of Section 8 (`\label{sec:reals}`, lines 2093–2152 of
`cover-spaces.tex` in `arXiv:2412.20835v1`):
- Nonzero reals $\mathbb{R}_*$ and incompleteness of the induced subtype cover structure on
  $\mathbb{R}_*$: lines 2093–2102.
- Open-subspace subbase $\mathcal{B}_S$ and regularity of $(S, \overline{\mathcal{B}_S})$:
  lines 2103–2118.
- Equality of subspace and ambient neighborhoods (`\label{lem:subspace-neighborhood}`):
  lines 2119–2133.
- Completeness of $(S, \overline{\mathcal{B}_S})$ when $X$ is complete: lines 2135–2152.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_20835

open Filter Set Topology

universe u v

/-! ### Iterated rather-below chains -/

/-- Iterated rather-below relation in a precover space `X`: `IteratedCoverRatherBelow n V S` holds
when there exist intermediate sets $V_1, \dots, V_n \subseteq X$ with
$V \prec_X V_1 \prec_X \dots \prec_X V_n \prec_X S$. -/
def IteratedCoverRatherBelow {X : Type u} [PrecoverSpace X] : ℕ → Set X → Set X → Prop
  | 0, V, S => CoverRatherBelow V S
  | n + 1, V, S => ∃ W : Set X, CoverRatherBelow V W ∧ IteratedCoverRatherBelow n W S

/-- Base case `n = 0` of `IteratedCoverRatherBelow`. -/
@[simp, grind =]
theorem iteratedCoverRatherBelow_zero {X : Type u} [PrecoverSpace X] (V S : Set X) :
    IteratedCoverRatherBelow 0 V S ↔ CoverRatherBelow V S := Iff.rfl

/-- Successor step `n + 1` of `IteratedCoverRatherBelow`. -/
@[simp, grind =]
theorem iteratedCoverRatherBelow_succ {X : Type u} [PrecoverSpace X] (n : ℕ) (V S : Set X) :
    IteratedCoverRatherBelow (n + 1) V S ↔
      ∃ W : Set X, CoverRatherBelow V W ∧ IteratedCoverRatherBelow n W S := Iff.rfl

/-- Any iterated rather-below chain from `V` to `S` implies `CoverRatherBelow V S`. -/
theorem IteratedCoverRatherBelow.coverRatherBelow {X : Type u} [PrecoverSpace X]
    {n : ℕ} {V S : Set X} (h : IteratedCoverRatherBelow n V S) : CoverRatherBelow V S := by
  induction n generalizing V with
  | zero => exact h
  | succ _ ih => obtain ⟨W, hVW, hWS⟩ := h; exact CoverRatherBelow.mono_right hVW (ih hWS).subset

/-- Any iterated rather-below chain from `V` to `S` implies `V ⊆ S`. -/
theorem IteratedCoverRatherBelow.subset {X : Type u} [PrecoverSpace X]
    {n : ℕ} {V S : Set X} (h : IteratedCoverRatherBelow n V S) : V ⊆ S :=
  h.coverRatherBelow.subset

/-- Left anti-monotonicity of `IteratedCoverRatherBelow`. -/
theorem IteratedCoverRatherBelow.mono_left {X : Type u} [PrecoverSpace X]
    {n : ℕ} {V' V S : Set X} (hV : V' ⊆ V) (h : IteratedCoverRatherBelow n V S) :
    IteratedCoverRatherBelow n V' S := by
  cases n with
  | zero => exact CoverRatherBelow.mono_left hV h
  | succ _ => obtain ⟨W, hVW, hWS⟩ := h; exact ⟨W, CoverRatherBelow.mono_left hV hVW, hWS⟩

/-- Right monotonicity of `IteratedCoverRatherBelow`. -/
theorem IteratedCoverRatherBelow.mono_right {X : Type u} [PrecoverSpace X]
    {n : ℕ} {V S S' : Set X} (h : IteratedCoverRatherBelow n V S) (hS : S ⊆ S') :
    IteratedCoverRatherBelow n V S' := by
  induction n generalizing V with
  | zero => exact CoverRatherBelow.mono_right h hS
  | succ _ ih => obtain ⟨W, hVW, hWS⟩ := h; exact ⟨W, hVW, ih hWS⟩

/-- Joint monotonicity of `IteratedCoverRatherBelow`. -/
theorem IteratedCoverRatherBelow.mono {X : Type u} [PrecoverSpace X]
    {n : ℕ} {V' V S S' : Set X} (hV : V' ⊆ V) (h : IteratedCoverRatherBelow n V S)
    (hS : S ⊆ S') : IteratedCoverRatherBelow n V' S' :=
  (h.mono_left hV).mono_right hS

/-- Pairwise intersection stability of `IteratedCoverRatherBelow`. -/
theorem IteratedCoverRatherBelow.inter {X : Type u} [PrecoverSpace X]
    {n : ℕ} {V V' S S' : Set X} (h : IteratedCoverRatherBelow n V S)
    (h' : IteratedCoverRatherBelow n V' S') :
    IteratedCoverRatherBelow n (V ∩ V') (S ∩ S') := by
  induction n generalizing V V' S S' with
  | zero => exact CoverRatherBelow.inter h h'
  | succ _ ih =>
    obtain ⟨W, hVW, hWS⟩ := h
    obtain ⟨W', hV'W', hW'S'⟩ := h'
    exact ⟨W ∩ W', CoverRatherBelow.inter hVW hV'W', ih hWS hW'S'⟩

/-- In a cover space `X`, every cover neighborhood `S` of `x` admits a cover neighborhood `V` of
`x` satisfying `IteratedCoverRatherBelow n V S`. -/
theorem IsCoverNhds.exists_iteratedCoverRatherBelow {X : Type u} [CoverSpace X]
    {x : X} {S : Set X} (hS : IsCoverNhds x S) (n : ℕ) :
    ∃ V : Set X, IsCoverNhds x V ∧ IteratedCoverRatherBelow n V S := by
  induction n with
  | zero => exact hS.exists_coverRatherBelow
  | succ _ ih =>
    obtain ⟨W, hxW, hWS⟩ := ih
    obtain ⟨V, hxV, hVW⟩ := hxW.exists_coverRatherBelow
    exact ⟨V, hxV, W, hVW, hWS⟩

/-! ### Open-subspace subbase $\mathcal{B}_S$ and cover space $(S, \overline{\mathcal{B}_S})$ -/

/-- The open-subspace subbase $\mathcal{B}_S$ on a subset `S` of a cover space `X`, consisting of
restrictions to `S` of Cauchy covers of `X` together with the iterated rather-below covers
`{V : Set S | IteratedCoverRatherBelow n (Subtype.val '' V) S}` for all `n : ℕ`. -/
def openSubspaceSubbase {X : Type u} [CoverSpace X] (S : Set X) : Set (Set (Set S)) :=
  {C : Set (Set S) | ∃ D : Set (Set X), IsCauchyCover D ∧
    C = (fun V : Set X ↦ (Subtype.val : S → X) ⁻¹' V) '' D} ∪
  {C : Set (Set S) | ∃ n : ℕ, C = {V : Set S | IteratedCoverRatherBelow n (Subtype.val '' V) S}}

/-- Unfolding equation for `openSubspaceSubbase`. -/
theorem openSubspaceSubbase_def {X : Type u} [CoverSpace X] (S : Set X) :
    openSubspaceSubbase S =
      {C : Set (Set S) | ∃ D : Set (Set X), IsCauchyCover D ∧
        C = (fun V : Set X ↦ (Subtype.val : S → X) ⁻¹' V) '' D} ∪
      {C : Set (Set S) | ∃ n : ℕ,
        C = {V : Set S | IteratedCoverRatherBelow n (Subtype.val '' V) S}} := rfl

/-- Pullback of any Cauchy cover of `X` along `Subtype.val : S → X` belongs to
`openSubspaceSubbase S`. -/
theorem mem_openSubspaceSubbase_of_isCauchyCover {X : Type u} [CoverSpace X] {S : Set X}
    {D : Set (Set X)} (hD : IsCauchyCover D) :
    ((fun V : Set X ↦ (Subtype.val : S → X) ⁻¹' V) '' D) ∈ openSubspaceSubbase S :=
  Or.inl ⟨D, hD, rfl⟩

/-- For every `n : ℕ`, the cover of subsets `V : Set S` whose image is `n`-times rather below `S`
belongs to `openSubspaceSubbase S`. -/
theorem mem_openSubspaceSubbase_iterated {X : Type u} [CoverSpace X] (S : Set X) (n : ℕ) :
    {V : Set S | IteratedCoverRatherBelow n (Subtype.val '' V) S} ∈ openSubspaceSubbase S :=
  Or.inr ⟨n, rfl⟩

/-- When `S` is a cover-open subset of a cover space `X`, `openSubspaceSubbase S` consists of set
covers of `S`. -/
theorem isPrecoverSubbase_openSubspaceSubbase {X : Type u} [CoverSpace X] {S : Set X}
    (hS : IsCoverOpen S) : IsPrecoverSubbase (openSubspaceSubbase S) := by
  rintro C (⟨D, hD, rfl⟩ | ⟨n, rfl⟩) <;> rw [isSetCover_iff] <;> intro x
  · obtain ⟨V, hVD, hxV⟩ := hD.exists_mem x.1
    exact ⟨Subtype.val ⁻¹' V, mem_image_of_mem _ hVD, hxV⟩
  · obtain ⟨V, hxV, hVS⟩ := (hS x.1 x.2).exists_iteratedCoverRatherBelow n
    exact ⟨Subtype.val ⁻¹' V, hVS.mono_left (image_preimage_subset Subtype.val V), hxV.mem⟩

/-- Precover space structure $(S, \overline{\mathcal{B}_S})$ on an open subset `S : Set X`. -/
@[instance_reducible]
def PrecoverSpace.openSubspace {X : Type u} [CoverSpace X] {S : Set X} (hS : IsCoverOpen S) :
    PrecoverSpace S :=
  PrecoverSpace.ofSubbase (openSubspaceSubbase S) (isPrecoverSubbase_openSubspaceSubbase hS)

private theorem isCoverMap_subtypeVal_precoverOpenSubspace {X : Type u} [instX : CoverSpace X]
    {S : Set X} (hS : IsCoverOpen S) :
    @IsCoverMap S X (PrecoverSpace.openSubspace hS) instX.toPrecoverSpace Subtype.val :=
  fun _ hD ↦ PrecoverClosure.of_mem (mem_openSubspaceSubbase_of_isCauchyCover hD)

/-- Regularity `(CR)` of `PrecoverSpace.openSubspace hS` on an open subset `S` of a cover space
`X`. -/
theorem isRegular_precoverOpenSubspace {X : Type u} [instX : CoverSpace X] {S : Set X}
    (hS : IsCoverOpen S) : (PrecoverSpace.openSubspace hS).IsRegular := by
  let pS := PrecoverSpace.openSubspace hS
  have hval := isCoverMap_subtypeVal_precoverOpenSubspace hS
  change ∀ C ∈ precoverClosure (openSubspaceSubbase S),
    {V : Set S | ∃ U ∈ C, @CoverRatherBelow S pS V U} ∈ precoverClosure (openSubspaceSubbase S)
  refine precoverClosure_regular_of_subbase (@CoverRatherBelow.univ_right S pS Set.univ)
    (@CoverRatherBelow.mono_right S pS) (@CoverRatherBelow.inter S pS) ?_
  rintro C (⟨D, hD, rfl⟩ | ⟨n, rfl⟩)
  · refine PrecoverClosure.of_refines
      (PrecoverClosure.of_mem (mem_openSubspaceSubbase_of_isCauchyCover hD.ratherBelow)) ?_
    rintro _ ⟨V', ⟨U', hU'D, hV'U'⟩, rfl⟩
    exact ⟨Subtype.val ⁻¹' V', ⟨Subtype.val ⁻¹' U', mem_image_of_mem _ hU'D,
      @IsCoverMap.coverRatherBelow_preimage S X pS instX.toPrecoverSpace Subtype.val hval V' U'
        hV'U'⟩, Subset.rfl⟩
  · refine PrecoverClosure.of_refines
      (PrecoverClosure.of_mem (mem_openSubspaceSubbase_iterated S (n + 1))) ?_
    rintro V ⟨W, hVW, hWS⟩
    refine ⟨V, ⟨Subtype.val ⁻¹' W, hWS.mono_left (image_preimage_subset Subtype.val W), ?_⟩,
      Subset.rfl⟩
    exact @CoverRatherBelow.mono_left S pS V (Subtype.val ⁻¹' (Subtype.val '' V))
      (Subtype.val ⁻¹' W) (subset_preimage_image Subtype.val V)
      (@IsCoverMap.coverRatherBelow_preimage S X pS instX.toPrecoverSpace Subtype.val hval
        (Subtype.val '' V) W hVW)

/-- The complete open-subspace cover structure $(S, \overline{\mathcal{B}_S})$ on a cover-open
subset `S` of a cover space `X`. -/
@[instance_reducible]
def CoverSpace.openSubspace {X : Type u} [CoverSpace X] {S : Set X} (hS : IsCoverOpen S) :
    CoverSpace S where
  __ := PrecoverSpace.openSubspace hS
  ratherBelow_mem _ hC := isRegular_precoverOpenSubspace hS hC

/-- Cauchy covers of `CoverSpace.openSubspace hS` equal
`precoverClosure (openSubspaceSubbase S)`. -/
theorem CoverSpace.openSubspace_cauchyCovers {X : Type u} [CoverSpace X] {S : Set X}
    (hS : IsCoverOpen S) :
    (CoverSpace.openSubspace hS).cauchyCovers = precoverClosure (openSubspaceSubbase S) := rfl

/-- The inclusion `Subtype.val : S → X` is a cover map with respect to
`CoverSpace.openSubspace hS`. -/
theorem isCoverMap_subtypeVal_openSubspace {X : Type u} [instX : CoverSpace X] {S : Set X}
    (hS : IsCoverOpen S) :
    @IsCoverMap S X (CoverSpace.openSubspace hS).toPrecoverSpace instX.toPrecoverSpace
      Subtype.val :=
  isCoverMap_subtypeVal_precoverOpenSubspace hS

/-- The induced subtype precover structure on `S` is coarser than
`(CoverSpace.openSubspace hS).toPrecoverSpace`. -/
theorem subtype_precoverSpace_le_openSubspace {X : Type u} [instX : CoverSpace X] {S : Set X}
    (hS : IsCoverOpen S) :
    (inferInstance : PrecoverSpace S) ≤ (CoverSpace.openSubspace hS).toPrecoverSpace :=
  (isCoverMap_iff_induced_le (CoverSpace.openSubspace hS).toPrecoverSpace
    instX.toPrecoverSpace).mp (isCoverMap_subtypeVal_openSubspace hS)

/-- Universal characterization of cover maps into `(S, CoverSpace.openSubspace hS)`. -/
theorem isCoverMap_into_openSubspace_iff {Z : Type v} {X : Type u} [instZ : PrecoverSpace Z]
    [instX : CoverSpace X] {S : Set X} (hS : IsCoverOpen S) {f : Z → S} :
    @IsCoverMap Z S instZ (CoverSpace.openSubspace hS).toPrecoverSpace f ↔
      IsCoverMap (Subtype.val ∘ f) ∧
        ∀ n : ℕ, IsCauchyCover ((fun V : Set S ↦ f ⁻¹' V) ''
          {V : Set S | IteratedCoverRatherBelow n (Subtype.val '' V) S}) := by
  refine ⟨fun hf ↦ ⟨@IsCoverMap.comp Z S X instZ (CoverSpace.openSubspace hS).toPrecoverSpace
    instX.toPrecoverSpace Subtype.val f (isCoverMap_subtypeVal_openSubspace hS) hf,
    fun n ↦ hf (PrecoverClosure.of_mem (mem_openSubspaceSubbase_iterated S n))⟩, ?_⟩
  rintro ⟨hf_val, hf_iter⟩
  refine @isCoverMap_of_subbase Z S instZ (CoverSpace.openSubspace hS).toPrecoverSpace
    (openSubspaceSubbase S) rfl f ?_
  rintro C (⟨D, hD, rfl⟩ | ⟨n, rfl⟩)
  · rw [← image_comp]; exact hf_val hD
  · exact hf_iter n

/-- Type wrapper equipping a subset `S : Set X` with the open-subspace cover structure
`CoverSpace.openSubspace` when `[Fact (IsCoverOpen S)]` is available. -/
def OpenSubspaceCover {X : Type u} (S : Set X) : Type u := S

/-- Canonical equivalence between the subtype `S` and `OpenSubspaceCover S`. -/
def OpenSubspaceCover.of {X : Type u} {S : Set X} : S ≃ OpenSubspaceCover S := Equiv.refl S

/-- Ambient inclusion `OpenSubspaceCover S → X`. -/
def OpenSubspaceCover.val {X : Type u} {S : Set X} (x : OpenSubspaceCover S) : X :=
  ((OpenSubspaceCover.of (S := S)).symm x).1

/-- Simp lemma evaluating `OpenSubspaceCover.val` on `OpenSubspaceCover.of x`. -/
@[simp]
theorem OpenSubspaceCover.val_of {X : Type u} {S : Set X} (x : S) :
    OpenSubspaceCover.val (OpenSubspaceCover.of x) = x.1 := rfl

/-- Every point of `OpenSubspaceCover S` belongs to `S` under `OpenSubspaceCover.val`. -/
theorem OpenSubspaceCover.val_mem {X : Type u} {S : Set X} (x : OpenSubspaceCover S) :
    x.val ∈ S := ((OpenSubspaceCover.of (S := S)).symm x).2

/-- Extensionality for `OpenSubspaceCover S` via `OpenSubspaceCover.val`. -/
@[ext]
theorem OpenSubspaceCover.ext {X : Type u} {S : Set X} {x y : OpenSubspaceCover S}
    (h : x.val = y.val) : x = y := Subtype.ext h

/-- Cover space instance on `OpenSubspaceCover S` for a cover-open subset `S : Set X`. -/
instance {X : Type u} [CoverSpace X] (S : Set X) [hS : Fact (IsCoverOpen S)] :
    CoverSpace (OpenSubspaceCover S) := CoverSpace.openSubspace hS.out

/-- The ambient inclusion `OpenSubspaceCover.val : OpenSubspaceCover S → X` is a cover map. -/
@[simp]
theorem isCoverMap_openSubspaceCoverVal {X : Type u} [CoverSpace X] (S : Set X)
    [hS : Fact (IsCoverOpen S)] : IsCoverMap (OpenSubspaceCover.val (S := S)) :=
  isCoverMap_subtypeVal_openSubspace hS.out

/-! ### Cover neighborhoods and induced topology of `(S, precoverClosure B_S)` -/

/-- For a cover-open subset `S : Set X`, `Subtype.val '' U` is an ambient cover neighborhood of
`x.1` iff `U` contains the restriction to `S` of an ambient cover neighborhood of `x.1`. -/
theorem isCoverNhds_image_iff_exists_preimage_subset {X : Type u} [CoverSpace X] {S : Set X}
    (hS : IsCoverOpen S) {x : S} {U : Set S} :
    IsCoverNhds x.1 (Subtype.val '' U) ↔
      ∃ W : Set X, IsCoverNhds x.1 W ∧ (Subtype.val : S → X) ⁻¹' W ⊆ U := by
  refine ⟨fun hU ↦ ⟨Subtype.val '' U, hU, (preimage_image_eq U Subtype.val_injective).subset⟩, ?_⟩
  rintro ⟨W, hW, hWU⟩
  exact (hW.inter (hS x.1 x.2)).mono fun y ⟨hyW, hyS⟩ ↦ ⟨⟨y, hyS⟩, hWU hyW, rfl⟩

/-- Cover neighborhoods of `x : S` in `CoverSpace.openSubspace hS` coincide with ambient cover
neighborhoods of `x.1` in `X`. -/
theorem isCoverNhds_openSubspace_iff {X : Type u} [instX : CoverSpace X] {S : Set X}
    (hS : IsCoverOpen S) {x : S} {U : Set S} :
    @IsCoverNhds S (CoverSpace.openSubspace hS).toPrecoverSpace x U ↔
      IsCoverNhds x.1 (Subtype.val '' U) := by
  constructor
  · intro hU
    let Fx : Filter S :=
      { sets := {W : Set S | IsCoverNhds x.1 (Subtype.val '' W)}
        univ_sets := by
          change IsCoverNhds x.1 (Subtype.val '' (Set.univ : Set S))
          rw [image_univ, Subtype.range_coe]; exact hS x.1 x.2
        sets_of_superset := fun hW hW' ↦ hW.mono (image_mono hW')
        inter_sets := fun hW₁ hW₂ ↦ by
          change IsCoverNhds x.1 (Subtype.val '' (_ ∩ _))
          rw [image_inter Subtype.val_injective]; exact hW₁.inter hW₂ }
    have hFxB : ∀ C ∈ openSubspaceSubbase S, (Fx.sets ∩ C).Nonempty := by
      rintro C (⟨D, hD, rfl⟩ | ⟨n, rfl⟩)
      · obtain ⟨V, hVD, hxV⟩ := hD.exists_isCoverNhds x.1
        exact ⟨Subtype.val ⁻¹' V,
          (isCoverNhds_image_iff_exists_preimage_subset hS).mpr ⟨V, hxV, Subset.rfl⟩,
          mem_image_of_mem _ hVD⟩
      · obtain ⟨V, hxV, hVS⟩ := (hS x.1 x.2).exists_iteratedCoverRatherBelow n
        exact ⟨Subtype.val ⁻¹' V,
          (isCoverNhds_image_iff_exists_preimage_subset hS).mpr ⟨V, hxV, Subset.rfl⟩,
          hVS.mono_left (image_preimage_subset Subtype.val V)⟩
    have hmem : {W : Set S | x ∈ W → W ⊆ U} ∈ precoverClosure (openSubspaceSubbase S) :=
      (@isCoverNhds_iff S (CoverSpace.openSubspace hS).toPrecoverSpace x U).mp hU
    obtain ⟨W, hWFx, hWU⟩ := precoverClosure_filter_nonempty hFxB _ hmem
    rcases hWFx.mem with ⟨y, hyW, hyx⟩
    exact hWFx.mono (image_mono (hWU (Subtype.ext hyx ▸ hyW)))
  · intro hU
    have hpre := @IsCoverMap.isCoverNhds_preimage S X
      (CoverSpace.openSubspace hS).toPrecoverSpace instX.toPrecoverSpace Subtype.val
      (isCoverMap_subtypeVal_openSubspace hS) x (Subtype.val '' U) hU
    rwa [preimage_image_eq U Subtype.val_injective] at hpre

/-- Preimage-inclusion form of `isCoverNhds_openSubspace_iff`. -/
theorem isCoverNhds_openSubspace_iff_exists {X : Type u} [CoverSpace X] {S : Set X}
    (hS : IsCoverOpen S) {x : S} {U : Set S} :
    @IsCoverNhds S (CoverSpace.openSubspace hS).toPrecoverSpace x U ↔
      ∃ W : Set X, IsCoverNhds x.1 W ∧ (Subtype.val : S → X) ⁻¹' W ⊆ U :=
  (isCoverNhds_openSubspace_iff hS).trans (isCoverNhds_image_iff_exists_preimage_subset hS)

/-- Characterization of cover neighborhoods in `OpenSubspaceCover S`. -/
@[simp]
theorem OpenSubspaceCover.isCoverNhds_iff {X : Type u} [CoverSpace X] {S : Set X}
    [hS : Fact (IsCoverOpen S)] {x : OpenSubspaceCover S} {U : Set (OpenSubspaceCover S)} :
    IsCoverNhds x U ↔ IsCoverNhds x.val (OpenSubspaceCover.val '' U) :=
  isCoverNhds_openSubspace_iff hS.out

/-- Preimage-inclusion characterization of cover neighborhoods in `OpenSubspaceCover S`. -/
theorem OpenSubspaceCover.isCoverNhds_iff_exists {X : Type u} [CoverSpace X] {S : Set X}
    [hS : Fact (IsCoverOpen S)] {x : OpenSubspaceCover S} {U : Set (OpenSubspaceCover S)} :
    IsCoverNhds x U ↔
      ∃ W : Set X, IsCoverNhds x.val W ∧ (OpenSubspaceCover.val (S := S)) ⁻¹' W ⊆ U :=
  isCoverNhds_openSubspace_iff_exists hS.out

/-- Cover-open subsets of `CoverSpace.openSubspace hS` are precisely subsets whose image in `X` is
cover-open. -/
theorem isCoverOpen_openSubspace_iff {X : Type u} [CoverSpace X] {S : Set X}
    (hS : IsCoverOpen S) {U : Set S} :
    @IsCoverOpen S (CoverSpace.openSubspace hS).toPrecoverSpace U ↔
      IsCoverOpen (Subtype.val '' U) := by
  refine ⟨?_, fun hU x hxU ↦ (isCoverNhds_openSubspace_iff hS).mpr (hU x.1 ⟨x, hxU, rfl⟩)⟩
  rintro hU _ ⟨x, hxU, rfl⟩
  exact (isCoverNhds_openSubspace_iff hS).mp (hU x hxU)

/-- The topology induced by `CoverSpace.openSubspace hS` coincides with the subspace topology
induced from `CoverSpace.toTopologicalSpace X`. -/
theorem CoverSpace.toTopologicalSpace_openSubspace {X : Type u} [CoverSpace X] {S : Set X}
    (hS : IsCoverOpen S) :
    @CoverSpace.toTopologicalSpace S (CoverSpace.openSubspace hS).toPrecoverSpace =
      @instTopologicalSpaceSubtype X (· ∈ S) (CoverSpace.toTopologicalSpace X) := by
  let tX : TopologicalSpace X := CoverSpace.toTopologicalSpace X
  refine TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun U ↦ ?_
  rw [← @isCoverNhds_iff_mem_nhds S (CoverSpace.openSubspace hS) x U,
    isCoverNhds_openSubspace_iff_exists hS, @nhds_induced X S tX Subtype.val x, mem_comap]
  simp_rw [@isCoverNhds_iff_mem_nhds X _ x.1]

/-! ### Separatedness and completeness of `(S, precoverClosure B_S)` -/

/-- For a cover-open subset `S` of a separated cover space `X`, `(S, CoverSpace.openSubspace hS)`
is separated. -/
theorem isSeparatedCover_openSubspace {X : Type u} [instX : CoverSpace X]
    [hsep : IsSeparatedCover X] {S : Set X} (hS : IsCoverOpen S) :
    @IsSeparatedCover S (CoverSpace.openSubspace hS) :=
  @isSeparatedCover_of_injective_isCauchyMap S X (CoverSpace.openSubspace hS) instX hsep
    Subtype.val Subtype.val_injective
    (@IsCoverMap.isCauchyMap S X (CoverSpace.openSubspace hS).toPrecoverSpace
      instX.toPrecoverSpace Subtype.val (isCoverMap_subtypeVal_openSubspace hS))

/-- `OpenSubspaceCover S` is separated whenever `X` is separated and `S` is cover-open. -/
instance {X : Type u} [CoverSpace X] [IsSeparatedCover X] (S : Set X)
    [hS : Fact (IsCoverOpen S)] : IsSeparatedCover (OpenSubspaceCover S) :=
  isSeparatedCover_openSubspace hS.out

/-- For a cover-open subset `S` of a complete cover space `X`, `(S, CoverSpace.openSubspace hS)`
is a complete cover space. -/
theorem isCompleteCover_openSubspace {X : Type u} [instX : CoverSpace X] [IsCompleteCover X]
    {S : Set X} (hS : IsCoverOpen S) :
    @IsCompleteCover S (CoverSpace.openSubspace hS) := by
  let cS : CoverSpace S := CoverSpace.openSubspace hS
  refine (@isCompleteCover_iff S cS).mpr ⟨isSeparatedCover_openSubspace hS, fun F hF ↦ ?_⟩
  have hval : @IsCauchyMap S X cS.toPrecoverSpace instX.toPrecoverSpace Subtype.val :=
    @IsCoverMap.isCauchyMap S X cS.toPrecoverSpace instX.toPrecoverSpace Subtype.val
      (isCoverMap_subtypeVal_openSubspace hS)
  have hG : IsCauchyFilter (Filter.map Subtype.val F) := hval hF
  have hC₀ : @IsCauchyCover S cS.toPrecoverSpace
      {V : Set S | IteratedCoverRatherBelow 0 (Subtype.val '' V) S} :=
    PrecoverClosure.of_mem (mem_openSubspaceSubbase_iterated S 0)
  obtain ⟨V, hVS, hVF⟩ :=
    @IsCauchyFilter.exists_mem_of_isCauchyCover S cS.toPrecoverSpace F hF _ hC₀
  have hVG : Subtype.val '' V ∈ Filter.map Subtype.val F :=
    mem_map.mpr (mem_of_superset hVF (subset_preimage_image Subtype.val V))
  have hpS : IsCoverNhds (cauchyFilterLim hG) S :=
    (isCoverNhds_cauchyFilterLim_iff hG).mpr ⟨Subtype.val '' V, hVG, hVS⟩
  let x : S := ⟨cauchyFilterLim hG, hpS.mem⟩
  refine ⟨x, (@coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv S cS F x).mp fun U hU ↦ ?_⟩
  have hUx : IsCoverNhds (cauchyFilterLim hG) (Subtype.val '' U) :=
    (isCoverNhds_openSubspace_iff hS).mp hU
  have hpre : Subtype.val ⁻¹' (Subtype.val '' U) ∈ F :=
    mem_map.mp (coverNhdsFilter_cauchyFilterLim_sets_subset hG hUx)
  rwa [preimage_image_eq U Subtype.val_injective] at hpre

/-- `OpenSubspaceCover S` is complete whenever `X` is complete and `S` is cover-open. -/
instance {X : Type u} [CoverSpace X] [IsCompleteCover X] (S : Set X)
    [hS : Fact (IsCoverOpen S)] : IsCompleteCover (OpenSubspaceCover S) :=
  isCompleteCover_openSubspace hS.out

/-! ### The cover space `RealNonzero` of nonzero reals and subtype counterexample -/

/-- The topology induced by the metric cover space structure on `ℝ` equals the standard topology
on `ℝ`. -/
theorem CoverSpace.toTopologicalSpace_real :
    CoverSpace.toTopologicalSpace ℝ = (inferInstance : TopologicalSpace ℝ) :=
  CoverSpace.toTopologicalSpace_ofPseudoMetric ℝ

/-- The set `{x : ℝ | x ≠ 0}` of nonzero real numbers is cover-open in `ℝ`. -/
theorem isCoverOpen_setOf_ne_zero : IsCoverOpen {x : ℝ | x ≠ 0} := by
  rw [← isOpen_toTopologicalSpace_iff, CoverSpace.toTopologicalSpace_real]
  exact isOpen_ne

/-- Typeclass witness that `{x : ℝ | x ≠ 0}` is cover-open in `ℝ`. -/
instance : Fact (IsCoverOpen {x : ℝ | x ≠ 0}) := ⟨isCoverOpen_setOf_ne_zero⟩

/-- The type $\mathbb{R}_*$ of nonzero real numbers, equipped below with the complete
open-subspace cover structure `CoverSpace.openSubspace isCoverOpen_setOf_ne_zero`. -/
def RealNonzero : Type := {x : ℝ // x ≠ 0}

/-- Equivalence between `{x : ℝ // x ≠ 0}` and `RealNonzero`. -/
def RealNonzero.of : {x : ℝ // x ≠ 0} ≃ RealNonzero := Equiv.refl _

/-- Underlying real value of an element of `RealNonzero`. -/
def RealNonzero.val (x : RealNonzero) : ℝ := x.1

/-- Simp lemma evaluating `RealNonzero.val` on `⟨x, hx⟩`. -/
@[simp]
theorem RealNonzero.val_mk (x : ℝ) (hx : x ≠ 0) : RealNonzero.val ⟨x, hx⟩ = x := rfl

/-- Every element of `RealNonzero` is nonzero as a real number. -/
theorem RealNonzero.ne_zero (x : RealNonzero) : x.val ≠ 0 := x.2

/-- Extensionality for `RealNonzero`. -/
@[ext]
theorem RealNonzero.ext {x y : RealNonzero} (h : x.val = y.val) : x = y := Subtype.ext h

/-- Reciprocal operation on `RealNonzero`. -/
noncomputable instance : Inv RealNonzero := ⟨fun x ↦ ⟨x.val⁻¹, inv_ne_zero x.2⟩⟩

/-- Reciprocal on `RealNonzero` is involutive. -/
noncomputable instance : InvolutiveInv RealNonzero where
  inv_inv x := RealNonzero.ext (inv_inv x.val)

/-- Underlying real value of `x⁻¹` in `RealNonzero`. -/
@[simp]
theorem RealNonzero.val_inv (x : RealNonzero) : (x⁻¹ : RealNonzero).val = x.val⁻¹ := rfl

/-- Open-subspace cover structure on `RealNonzero` ($\mathbb{R}_*$). -/
instance : CoverSpace RealNonzero := CoverSpace.openSubspace isCoverOpen_setOf_ne_zero

/-- Cauchy covers of `RealNonzero` equal
`precoverClosure (openSubspaceSubbase {x : ℝ | x ≠ 0})`. -/
theorem RealNonzero.cauchyCovers_eq :
    PrecoverSpace.cauchyCovers (X := RealNonzero) =
      precoverClosure (openSubspaceSubbase {x : ℝ | x ≠ 0}) := rfl

/-- `RealNonzero` is a separated cover space. -/
instance : IsSeparatedCover RealNonzero := isSeparatedCover_openSubspace isCoverOpen_setOf_ne_zero

/-- Completeness of `RealNonzero` from completeness of the cover space `ℝ`. -/
theorem isCompleteCover_realNonzero (h : IsCompleteCover ℝ) : IsCompleteCover RealNonzero :=
  @isCompleteCover_openSubspace ℝ _ h {x : ℝ | x ≠ 0} isCoverOpen_setOf_ne_zero

/-- The ambient inclusion `RealNonzero.val : RealNonzero → ℝ` is a cover map. -/
@[simp]
theorem isCoverMap_realNonzeroVal : IsCoverMap RealNonzero.val :=
  isCoverMap_subtypeVal_openSubspace isCoverOpen_setOf_ne_zero

/-- `Subtype.val` form of `isCoverMap_realNonzeroVal`. -/
theorem isCoverMap_subtypeVal_realNonzero : IsCoverMap (X := RealNonzero) Subtype.val :=
  isCoverMap_realNonzeroVal

/-- Characterization of cover neighborhoods in `RealNonzero`. -/
@[simp]
theorem RealNonzero.isCoverNhds_iff {x : RealNonzero} {U : Set RealNonzero} :
    IsCoverNhds x U ↔ IsCoverNhds x.val (RealNonzero.val '' U) :=
  isCoverNhds_openSubspace_iff isCoverOpen_setOf_ne_zero

/-- The subset `{x : ℝ | x ≠ 0}` is cover-dense in `ℝ`. -/
theorem isCoverDense_setOf_ne_zero : IsCoverDense {x : ℝ | x ≠ 0} := by
  intro x V hV
  rw [isCoverNhds_iff_mem_nhds, CoverSpace.toTopologicalSpace_real, Metric.mem_nhds_iff] at hV
  obtain ⟨ε, hε, hball⟩ := hV
  by_cases hx : x = 0
  · subst hx
    refine ⟨ε / 2, hball ?_, ne_of_gt (half_pos hε)⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
  · exact ⟨x, hball (Metric.mem_ball_self hε), hx⟩

/-- With the induced subtype cover structure from `ℝ`, the inclusion
`Subtype.val : {x : ℝ | x ≠ 0} → ℝ` is a dense cover embedding. -/
theorem isDenseCoverEmbedding_subtypeVal_ne_zero :
    IsDenseCoverEmbedding (Subtype.val : {x : ℝ | x ≠ 0} → ℝ) := by
  rw [isDenseCoverEmbedding_iff, Subtype.range_coe]
  exact ⟨isCoverEmbedding_subtypeVal {x : ℝ | x ≠ 0}, isCoverDense_setOf_ne_zero⟩

/-- Given completeness of `ℝ`, the completion of the induced subtype cover space
`{x : ℝ | x ≠ 0}` is canonically cover-equivalent to the entire real line `ℝ`. -/
noncomputable def completionSubtypeNeZeroCoverEquivReal (h : IsCompleteCover ℝ) :
    CoverEquiv (CoverCompletion {x : ℝ | x ≠ 0}) ℝ :=
  @completionCoverEquiv {x : ℝ | x ≠ 0} ℝ _ _ h Subtype.val
    isDenseCoverEmbedding_subtypeVal_ne_zero

private abbrev zeroLiftFilter : Filter {x : ℝ | x ≠ 0} :=
  liftCauchyFilter (Subtype.val : {x : ℝ | x ≠ 0} → ℝ) (coverNhdsFilter (0 : ℝ))

private theorem isCauchyFilter_zeroLiftFilter : IsCauchyFilter zeroLiftFilter :=
  isCauchyFilter_liftCauchyFilter isDenseCoverEmbedding_subtypeVal_ne_zero
    (isCauchyFilter_coverNhdsFilter (0 : ℝ))

private theorem cauchyFilterEquiv_zeroLiftFilter :
    CauchyFilterEquiv (Filter.map Subtype.val zeroLiftFilter) (coverNhdsFilter (0 : ℝ)) :=
  cauchyFilterEquiv_map_liftCauchyFilter Subtype.val (isCauchyFilter_coverNhdsFilter (0 : ℝ))

/-- Equipped with the induced subtype cover structure from `ℝ`, `{x : ℝ | x ≠ 0}` is not a
complete cover space. -/
theorem not_isCompleteCover_subtype_ne_zero : ¬ IsCompleteCover {x : ℝ | x ≠ 0} := by
  intro hcomp
  have hF := isCauchyFilter_zeroLiftFilter
  obtain ⟨y, hy⟩ := hcomp.exists_cauchyFilterEquiv_coverNhdsFilter hF
  have hy_sub :
      (coverNhdsFilter y.1).sets ⊆ (Filter.map Subtype.val (coverNhdsFilter y)).sets :=
    fun _ hU ↦ mem_map.mpr (mem_coverNhdsFilter_iff.mpr
      (isCoverMap_subtypeVal.isCoverNhds_preimage (mem_coverNhdsFilter_iff.mp hU)))
  have hy_equiv :=
    cauchyFilterEquiv_of_sets_subset_left (isCauchyFilter_coverNhdsFilter y.1) hy_sub
  have hyF := hy_equiv.trans ((isProperFilter_coverNhdsFilter y).map Subtype.val)
    (isCoverMap_subtypeVal.isCauchyMap.cauchyFilterEquiv hF hy).symm
  have hy0 := hyF.trans (hF.isProperFilter.map Subtype.val) cauchyFilterEquiv_zeroLiftFilter
  exact y.2 (PointsEquiv.eq (pointsEquiv_iff_cauchyFilterEquiv_coverNhdsFilter.mpr hy0))

/-- The open-subspace cover structure on `{x : ℝ | x ≠ 0}` is strictly finer than the induced
subtype cover structure from `ℝ`. -/
theorem subtype_precoverSpace_lt_openSubspace_ne_zero :
    (inferInstance : PrecoverSpace {x : ℝ | x ≠ 0}) <
      (CoverSpace.openSubspace isCoverOpen_setOf_ne_zero).toPrecoverSpace := by
  refine lt_of_le_not_ge (subtype_precoverSpace_le_openSubspace isCoverOpen_setOf_ne_zero) ?_
  intro hge
  have hF := isCauchyFilter_zeroLiftFilter
  obtain ⟨V, hVS, hVF⟩ := hF.exists_mem_of_isCauchyCover
    (hge (PrecoverClosure.of_mem (mem_openSubspaceSubbase_iterated {x : ℝ | x ≠ 0} 0)))
  have hVG : Subtype.val '' V ∈ Filter.map Subtype.val zeroLiftFilter :=
    mem_map.mpr (mem_of_superset hVF (subset_preimage_image Subtype.val V))
  have h0_nhds : IsCoverNhds (0 : ℝ) {x : ℝ | x ≠ 0} :=
    cauchyFilterEquiv_zeroLiftFilter.mem_of_coverRatherBelow
      (hF.isProperFilter.map Subtype.val) hVS hVG
  exact h0_nhds.mem rfl

/-- Equipped with the induced subtype cover structure from `ℝ`, the reciprocal map
`x ↦ (x.1)⁻¹ : {x : ℝ | x ≠ 0} → ℝ` is not a Cauchy map. -/
theorem not_isCauchyMap_inv_subtype_ne_zero :
    ¬ IsCauchyMap (fun x : {x : ℝ | x ≠ 0} ↦ (x.1)⁻¹) := by
  intro hinv
  let g : {x : ℝ | x ≠ 0} → ℝ := fun x ↦ (x.1)⁻¹
  have hgF : IsCauchyFilter (Filter.map g zeroLiftFilter) :=
    hinv.map isCauchyFilter_zeroLiftFilter
  obtain ⟨c, hc⟩ :=
    (isCauchyFilter_ofPseudoMetric_iff_ball hgF.isProperFilter).mp hgF 1 zero_lt_one
  obtain ⟨V, V', hVg, hV'V, hV'0⟩ := mem_liftCauchyFilter_iff.mp (mem_map.mp hc)
  have hV0 : V ∈ 𝓝 (0 : ℝ) := by
    have hV0_nhds : IsCoverNhds (0 : ℝ) V := IsCoverNhds.mono hV'0 hV'V.subset
    rwa [isCoverNhds_iff_mem_nhds, CoverSpace.toTopologicalSpace_real] at hV0_nhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV0
  have hc2_pos : 0 < |c| + 2 := by positivity
  let t : ℝ := min (δ / 2) ((|c| + 2)⁻¹)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (inv_pos.mpr hc2_pos)
  have htV : t ∈ V := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have ht_mem : (⟨t, ne_of_gt ht_pos⟩ : {x : ℝ | x ≠ 0}) ∈ g ⁻¹' Metric.ball c 1 := hVg htV
  have hdist : |t⁻¹ - c| < 1 := by simpa [g, Metric.mem_ball, Real.dist_eq] using ht_mem
  have hinv_ge : |c| + 2 ≤ t⁻¹ := by
    have := inv_anti₀ ht_pos (min_le_right _ _); rwa [inv_inv] at this
  have hlt_abs : t⁻¹ - c ≤ |t⁻¹ - c| := le_abs_self _
  have hc_le : -|c| ≤ -c := neg_le_neg (le_abs_self c)
  linarith

/-- Equipped with the induced subtype cover structure from `ℝ`, the reciprocal map
`x ↦ (x.1)⁻¹ : {x : ℝ | x ≠ 0} → ℝ` is not a cover map. -/
theorem not_isCoverMap_inv_to_real_subtype_ne_zero :
    ¬ IsCoverMap (fun x : {x : ℝ | x ≠ 0} ↦ (x.1)⁻¹) :=
  fun h ↦ not_isCauchyMap_inv_subtype_ne_zero h.isCauchyMap

/-- Equipped with the induced subtype cover structure from `ℝ`, the reciprocal endomap
`x ↦ x⁻¹` on `{x : ℝ | x ≠ 0}` is not a cover map. -/
theorem not_isCoverMap_inv_subtype_ne_zero :
    ¬ IsCoverMap (fun x : {x : ℝ | x ≠ 0} ↦ (⟨(x.1)⁻¹, inv_ne_zero x.2⟩ : {x : ℝ | x ≠ 0})) := by
  rw [isCoverMap_subtypeMk_iff (fun x : {x : ℝ | x ≠ 0} ↦ inv_ne_zero x.2)]
  exact not_isCoverMap_inv_to_real_subtype_ne_zero

end Papers.arxiv_2412_20835
