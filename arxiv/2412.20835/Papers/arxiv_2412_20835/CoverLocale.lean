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

public import Papers.arxiv_2412_20835.Coverage
public import Papers.arxiv_2412_20835.StrongCompletion
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IsLUB

/-!
# The Locale of a Precover Space, Generating Sets, and Localic Reals

This module constructs the regular locale $L(X)$ associated to every precover space $X$ via a
meet-coverage on `Set X`, establishes the Cauchy-cover, top-join, and point-neighborhood
characterizations of inequalities in $L(X)$ for strongly regular cover spaces, develops generating
families for strongly regular cover spaces and their induced join-generation of $L(X)$, defines the
locale $\mathbb{R}_l$ of real numbers from rational open intervals, and proves the locale
isomorphism $\mathbb{R}_l \cong L(\mathbb{R})$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.20835».precoverMeetCoverageRel`,
  `Papers.«arxiv-2412.20835».precoverMeetCoverage`,
  `Papers.«arxiv-2412.20835».PrecoverLocaleFrame`,
  `Papers.«arxiv-2412.20835».CoverLocale`,
  `Papers.«arxiv-2412.20835».coverLocalePrincipal`: the generating coverage on `Set X`, the frame
  of opens of $L(X)$, the locale $L(X)$, and the principal open map $U \mapsto [U]$.
- `Papers.«arxiv-2412.20835».instIsRegularFramePrecoverLocaleFrame`,
  `Papers.«arxiv-2412.20835».instIsRegularFrameCoverLocale`: regularity of $L(X)$ for every
  precover space $X$.
- `Papers.«arxiv-2412.20835».IsCoverMap.coverLocaleFrameHom`,
  `Papers.«arxiv-2412.20835».strongRegCovToLocale`,
  `Papers.«arxiv-2412.20835».CoverEquiv.coverLocaleIso`: functoriality of $L(-)$ along cover maps
  into strongly regular cover spaces and along precover equivalences.
- `Papers.«arxiv-2412.20835».isCauchyCover_compl_union_range_of_le_iSup`,
  `Papers.«arxiv-2412.20835».isCauchyCover_compl_union_of_le_biSup`,
  `Papers.«arxiv-2412.20835».isCauchyCover_iff_biSup_coverLocalePrincipal_eq_top`,
  `Papers.«arxiv-2412.20835».exists_isCoverNhds_of_le_iSup_coverLocalePrincipal`: constructive
  Cauchy-cover, top-join, and point-neighborhood characterizations of join bounds in $L(X)$.
- `Papers.«arxiv-2412.20835».GeneratesCoverSpace`,
  `Papers.«arxiv-2412.20835».generatesCoverSpace_openBalls`,
  `Papers.«arxiv-2412.20835».generatesCoverSpace_ratIoo_real`,
  `Papers.«arxiv-2412.20835».coverLocalePrincipal_eq_biSup_base_stronglyRatherBelow`,
  `Papers.«arxiv-2412.20835».coverLocalePrincipal_eq_biSup_generatesCoverSpace`,
  `Papers.«arxiv-2412.20835».eq_biSup_generatesCoverSpace`: generating sets of subsets for
  strongly regular cover spaces and join-generation of $L(X)$.
- `Papers.«arxiv-2412.20835».RatIntervalGen`,
  `Papers.«arxiv-2412.20835».localicRealCoverage`,
  `Papers.«arxiv-2412.20835».LocalicRealFrame`,
  `Papers.«arxiv-2412.20835».LocalicRealLocale`,
  `Papers.«arxiv-2412.20835».localicRealToCoverLocaleFrameHom`,
  `Papers.«arxiv-2412.20835».coverLocaleToLocalicRealFrameHom`,
  `Papers.«arxiv-2412.20835».localicRealFrameOrderIso`,
  `Papers.«arxiv-2412.20835».localicRealLocaleIso`: presentation of the localic reals
  $\mathbb{R}_l$ and the isomorphism $\mathbb{R}_l \cong L(\mathbb{R})$.

## Source correspondence

Corresponds to the second part of Section 7 (`\label{sec:locales}`, lines 1709–1793) and the
localic-reals portion of Section 8 (`\label{sec:reals}`, lines 1960–2019) of `cover-spaces.tex`
in `arXiv:2412.20835v1`:
- Definition of $L(X)$ and regularity (`\label{lem:cover-locale-regular}`): lines 1709–1731.
- Cauchy-cover characterization (`\label{lem:locale-cover}`), properness characterization
  (`\label{lem:locale-top-cover}`), and point-neighborhood lemma
  (`\label{lem:locale-point-cover}`): lines 1735–1793.
- Localic reals $\mathbb{R}_l$, generating sets for strongly regular cover spaces, base strong
  regularity (`\label{lem:gen-regular}`), join generation (`\label{lem:locale-gen}`), and the
  isomorphism $\mathbb{R}_l \cong L(\mathbb{R})$: lines 1960–2019.
-/

@[expose] public section

namespace Papers.arxiv_2412_20835

open CategoryTheory Opposite Order Set Topology

universe u v w

/-! ### Generating coverage and locale $L(X)$ of a precover space -/

section PrecoverLocale
variable {X : Type u} [PrecoverSpace X]

variable (X) in
/-- Generating coverage relation on `Set X` defining the frame of opens of the locale associated to
a precover space `X`: intersections with a Cauchy cover, strongly-rather-below shrinkings, and the
empty cover of `∅`. -/
def precoverMeetCoverageRel (U : Set X) (W : Set (Set X)) : Prop :=
  (∃ C : Set (Set X), IsCauchyCover C ∧ W = (fun V ↦ U ∩ V) '' C) ∨
    W = {V : Set X | CoverStronglyRatherBelow V U} ∨ (U = ∅ ∧ W = ∅)
variable (X) in
/-- Definitional equality for `precoverMeetCoverageRel`. -/
theorem precoverMeetCoverageRel_def (U : Set X) (W : Set (Set X)) :
    precoverMeetCoverageRel X U W =
      ((∃ C : Set (Set X), IsCauchyCover C ∧ W = (fun V ↦ U ∩ V) '' C) ∨
        W = {V : Set X | CoverStronglyRatherBelow V U} ∨ (U = ∅ ∧ W = ∅)) := rfl
/-- Unfolding equivalence for `precoverMeetCoverageRel`. -/
theorem precoverMeetCoverageRel_iff {U : Set X} {W : Set (Set X)} :
    precoverMeetCoverageRel X U W ↔
      (∃ C : Set (Set X), IsCauchyCover C ∧ W = (fun V ↦ U ∩ V) '' C) ∨
        W = {V : Set X | CoverStronglyRatherBelow V U} ∨ (U = ∅ ∧ W = ∅) := Iff.rfl
/-- First generating clause: `{U ∩ V | V ∈ C}` covers `U` for every Cauchy cover `C`. -/
theorem precoverMeetCoverageRel_inter_image_of_isCauchyCover {C : Set (Set X)}
    (hC : IsCauchyCover C) (U : Set X) :
    precoverMeetCoverageRel X U ((fun V ↦ U ∩ V) '' C) := Or.inl ⟨C, hC, rfl⟩
/-- Second generating clause: `{V | CoverStronglyRatherBelow V U}` covers `U`. -/
theorem precoverMeetCoverageRel_coverStronglyRatherBelow (U : Set X) :
    precoverMeetCoverageRel X U {V : Set X | CoverStronglyRatherBelow V U} := Or.inr (Or.inl rfl)
variable (X) in
/-- Third generating clause: `∅` covers `∅`. -/
theorem precoverMeetCoverageRel_empty : precoverMeetCoverageRel X ∅ ∅ :=
  Or.inr (Or.inr ⟨rfl, rfl⟩)

variable (X) in
/-- The `MeetCoverage` on `Set X` generating the locale $L(X)$ of a precover space `X`. -/
def precoverMeetCoverage : MeetCoverage (Set X) where
  rel := precoverMeetCoverageRel X
  le_of_mem _ _ hrel B hBW := by
    rcases hrel with ⟨C, _, rfl⟩ | rfl | ⟨_, rfl⟩
    · rcases hBW with ⟨_, _, rfl⟩; exact inter_subset_left
    · exact hBW.subset
    · exact False.elim hBW
  pullback U U' _ hrel hU'U := by
    rcases hrel with ⟨C, hC, rfl⟩ | rfl | ⟨rfl, rfl⟩
    · refine ⟨(fun V ↦ U' ∩ V) '' C, Or.inl ⟨C, hC, rfl⟩, ?_⟩
      rintro _ ⟨V, hVC, rfl⟩
      exact ⟨U ∩ V, mem_image_of_mem _ hVC, inter_subset_inter_left V hU'U⟩
    · exact ⟨{V : Set X | CoverStronglyRatherBelow V U'}, Or.inr (Or.inl rfl),
        fun V hVU' ↦ ⟨V, hVU'.mono_right hU'U, Subset.rfl⟩⟩
    · rw [subset_empty_iff.mp hU'U]
      exact ⟨∅, Or.inr (Or.inr ⟨rfl, rfl⟩), fun _ h ↦ False.elim h⟩
variable (X) in
/-- Characterization of `(precoverMeetCoverage X).rel`. -/
@[simp] theorem precoverMeetCoverage_rel (U : Set X) (W : Set (Set X)) :
    (precoverMeetCoverage X).rel U W ↔ precoverMeetCoverageRel X U W := Iff.rfl
variable (X) in
/-- The frame of opens of the locale $L(X)$ associated to a precover space `X`. -/
abbrev PrecoverLocaleFrame : Type u := CoverageIdeal (precoverMeetCoverage X)
variable (X) in
/-- The locale $L(X)$ associated to a precover space `X`. -/
def CoverLocale : Locale.{u} := (precoverMeetCoverage X).toLocale
variable (X) in
/-- Definitional equality for `CoverLocale`. -/
theorem coverLocale_def : CoverLocale X = (precoverMeetCoverage X).toLocale := rfl
variable (X) in
/-- Underlying frame carrier of `CoverLocale X`. -/
@[simp] theorem coe_coverLocale : ↥(CoverLocale X) = PrecoverLocaleFrame X := rfl

/-- Principal open `[U]` in `PrecoverLocaleFrame X` generated by a subset `U : Set X`. -/
def coverLocalePrincipal (U : Set X) : PrecoverLocaleFrame X :=
  CoverageIdeal.principal (precoverMeetCoverage X) U
/-- Definitional equality for `coverLocalePrincipal`. -/
theorem coverLocalePrincipal_def (U : Set X) :
    coverLocalePrincipal U = CoverageIdeal.principal (precoverMeetCoverage X) U := rfl
/-- Membership in `coverLocalePrincipal U` is `CoverageClosure (precoverMeetCoverage X) V {U}`. -/
@[simp] theorem mem_coverLocalePrincipal_iff {U V : Set X} :
    V ∈ coverLocalePrincipal U ↔ CoverageClosure (precoverMeetCoverage X) V {U} :=
  CoverageIdeal.mem_principal_iff
/-- Every subset belongs to its own principal open ideal. -/
theorem mem_coverLocalePrincipal_self (U : Set X) : U ∈ coverLocalePrincipal U :=
  CoverageIdeal.mem_principal_self (precoverMeetCoverage X) U
/-- `coverLocalePrincipal U ≤ I` holds if and only if `U ∈ I`. -/
@[simp] theorem coverLocalePrincipal_le_iff {U : Set X} {I : PrecoverLocaleFrame X} :
    coverLocalePrincipal U ≤ I ↔ U ∈ I := CoverageIdeal.principal_le_iff
/-- Monotonicity of `coverLocalePrincipal`. -/
theorem coverLocalePrincipal_mono : Monotone (coverLocalePrincipal (X := X)) :=
  CoverageIdeal.principal_mono (precoverMeetCoverage X)
/-- The empty subset generates `⊥` in `PrecoverLocaleFrame X`. -/
@[simp] theorem coverLocalePrincipal_empty : coverLocalePrincipal (∅ : Set X) = ⊥ :=
  CoverageIdeal.principal_eq_bot_of_rel_empty (precoverMeetCoverageRel_empty X)
/-- The whole space `Set.univ` generates `⊤` in `PrecoverLocaleFrame X`. -/
@[simp] theorem coverLocalePrincipal_univ : coverLocalePrincipal (Set.univ : Set X) = ⊤ :=
  CoverageIdeal.principal_top (precoverMeetCoverage X)
/-- `coverLocalePrincipal` preserves binary intersections as binary meets. -/
@[simp] theorem coverLocalePrincipal_inter (U V : Set X) :
    coverLocalePrincipal (U ∩ V) = coverLocalePrincipal U ⊓ coverLocalePrincipal V :=
  CoverageIdeal.principal_inf (precoverMeetCoverage X) U V
/-- Every open `I : PrecoverLocaleFrame X` is the join of `coverLocalePrincipal U` over `U ∈ I`. -/
theorem eq_biSup_coverLocalePrincipal (I : PrecoverLocaleFrame X) :
    I = ⨆ U ∈ I, coverLocalePrincipal U := CoverageIdeal.eq_biSup_principal I
/-- Indexed join inequality characterization for `coverLocalePrincipal`. -/
theorem coverLocalePrincipal_le_iSup_iff {ι : Sort*} {U : Set X} {V : ι → Set X} :
    coverLocalePrincipal U ≤ (⨆ j, coverLocalePrincipal (V j)) ↔
      CoverageClosure (precoverMeetCoverage X) U (Set.range V) :=
  CoverageIdeal.principal_le_iSup_principal_iff
/-- Bounded join inequality characterization for `coverLocalePrincipal`. -/
theorem coverLocalePrincipal_le_biSup_iff {U : Set X} {S : Set (Set X)} :
    coverLocalePrincipal U ≤ (⨆ V ∈ S, coverLocalePrincipal V) ↔
      CoverageClosure (precoverMeetCoverage X) U S :=
  CoverageIdeal.principal_le_biSup_principal_iff
/-- Set-image join inequality characterization for `coverLocalePrincipal`. -/
theorem coverLocalePrincipal_le_sSup_image_iff {U : Set X} {S : Set (Set X)} :
    coverLocalePrincipal U ≤ sSup (coverLocalePrincipal '' S) ↔
      CoverageClosure (precoverMeetCoverage X) U S :=
  CoverageIdeal.principal_le_sSup_image_principal_iff

/-- For every Cauchy cover `C` and subset `U`, `[U] = ⨆ V ∈ C, [U ∩ V]`. -/
theorem coverLocalePrincipal_eq_biSup_inter_of_isCauchyCover {C : Set (Set X)}
    (hC : IsCauchyCover C) (U : Set X) :
    coverLocalePrincipal U = ⨆ V ∈ C, coverLocalePrincipal (U ∩ V) := by
  have h := CoverageIdeal.principal_eq_biSup_of_rel (cov := precoverMeetCoverage X)
    (precoverMeetCoverageRel_inter_image_of_isCauchyCover hC U)
  simpa only [coverLocalePrincipal_def, iSup_image] using h
/-- Every Cauchy cover `C` of `X` joins to `⊤` in `PrecoverLocaleFrame X`. -/
theorem biSup_coverLocalePrincipal_eq_top_of_isCauchyCover {C : Set (Set X)}
    (hC : IsCauchyCover C) : (⨆ V ∈ C, coverLocalePrincipal V) = ⊤ := by
  have h := coverLocalePrincipal_eq_biSup_inter_of_isCauchyCover hC Set.univ
  simpa only [coverLocalePrincipal_univ, univ_inter] using h.symm
/-- `sSup` image form of `biSup_coverLocalePrincipal_eq_top_of_isCauchyCover`. -/
theorem sSup_image_coverLocalePrincipal_eq_top_of_isCauchyCover {C : Set (Set X)}
    (hC : IsCauchyCover C) : sSup (coverLocalePrincipal '' C) = ⊤ := by
  rw [sSup_image, biSup_coverLocalePrincipal_eq_top_of_isCauchyCover hC]

/-- Every principal open `[U]` equals the join of `[V]` over all `V` strongly rather below `U`. -/
theorem coverLocalePrincipal_eq_biSup_coverStronglyRatherBelow (U : Set X) :
    coverLocalePrincipal U =
      ⨆ (V : Set X) (_ : CoverStronglyRatherBelow V U), coverLocalePrincipal V := by
  refine le_antisymm ?_ (iSup₂_le fun _ hVU ↦ coverLocalePrincipal_mono hVU.subset)
  exact (CoverageIdeal.principal_le_biSup_of_rel (cov := precoverMeetCoverage X)
    (precoverMeetCoverageRel_coverStronglyRatherBelow U)).trans
      (iSup₂_le fun V hVU ↦ le_iSup₂_of_le V hVU le_rfl)

/-- `[Vᶜ]` is bounded above by the Heyting pseudocomplement `[V]ᶜ`. -/
theorem coverLocalePrincipal_compl_le_compl (V : Set X) :
    coverLocalePrincipal Vᶜ ≤ (coverLocalePrincipal V)ᶜ := by
  rw [le_compl_iff_disjoint_left, disjoint_iff, ← coverLocalePrincipal_inter, inter_compl_self,
    coverLocalePrincipal_empty]

/-- If `V` is strongly rather below `U`, then `[Vᶜ] ⊔ [U] = ⊤` in `PrecoverLocaleFrame X`. -/
theorem coverLocalePrincipal_compl_sup_eq_top_of_coverStronglyRatherBelow {V U : Set X}
    (hVU : CoverStronglyRatherBelow V U) :
    coverLocalePrincipal Vᶜ ⊔ coverLocalePrincipal U = ⊤ := by
  have h :=
    biSup_coverLocalePrincipal_eq_top_of_isCauchyCover (coverStronglyRatherBelow_iff.mp hVU)
  simpa only [iSup_pair] using h

/-- If `V` is strongly rather below `U` in `X`, then `[V]` is rather below `[U]` in the frame
`PrecoverLocaleFrame X`. -/
theorem CoverStronglyRatherBelow.ratherBelow_coverLocalePrincipal {V U : Set X}
    (hVU : CoverStronglyRatherBelow V U) :
    Order.RatherBelow (coverLocalePrincipal V) (coverLocalePrincipal U) := by
  rw [Order.ratherBelow_iff]
  exact eq_top_iff.mpr <| (coverLocalePrincipal_compl_sup_eq_top_of_coverStronglyRatherBelow
    hVU).symm.le.trans (sup_le_sup_right (coverLocalePrincipal_compl_le_compl V) _)

variable (X) in
/-- For every precover space `X`, the frame `PrecoverLocaleFrame X` of opens of $L(X)$ is a regular
frame. -/
instance instIsRegularFramePrecoverLocaleFrame : Order.IsRegularFrame (PrecoverLocaleFrame X) where
  eq_sSup_ratherBelow I := by
    refine le_antisymm ?_ (sSup_le fun _ hx ↦ hx.le)
    conv_lhs => rw [eq_biSup_coverLocalePrincipal I]
    refine iSup₂_le fun U hUI ↦ ?_
    rw [coverLocalePrincipal_eq_biSup_coverStronglyRatherBelow U]
    exact iSup₂_le fun _ hVU ↦ le_sSup
      (hVU.ratherBelow_coverLocalePrincipal.mono le_rfl (coverLocalePrincipal_le_iff.mpr hUI))

variable (X) in
/-- For every precover space `X`, the locale `CoverLocale X` is regular. -/
instance instIsRegularFrameCoverLocale : Order.IsRegularFrame (CoverLocale X) :=
  instIsRegularFramePrecoverLocaleFrame X

end PrecoverLocale

/-! ### Functoriality along cover maps and precover equivalences -/

section Functoriality

/-- Shrinking preimage joins preserve binary intersections. -/
theorem pullbackShrink_inter {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] (f : X → Y) (U₁ U₂ : Set Y) :
    (⨆ (V : Set Y) (_ : CoverStronglyRatherBelow V (U₁ ∩ U₂)), coverLocalePrincipal (f ⁻¹' V)) =
      (⨆ (V : Set Y) (_ : CoverStronglyRatherBelow V U₁), coverLocalePrincipal (f ⁻¹' V)) ⊓
        (⨆ (V : Set Y) (_ : CoverStronglyRatherBelow V U₂), coverLocalePrincipal (f ⁻¹' V)) := by
  refine le_antisymm (iSup₂_le fun V hV ↦ le_inf
    (le_iSup₂_of_le V (hV.mono_right inter_subset_left) le_rfl)
    (le_iSup₂_of_le V (hV.mono_right inter_subset_right) le_rfl)) ?_
  rw [iSup₂_inf_eq]; refine iSup₂_le fun V₁ hV₁ ↦ ?_
  rw [inf_iSup₂_eq]; refine iSup₂_le fun V₂ hV₂ ↦ ?_
  rw [← coverLocalePrincipal_inter, ← preimage_inter]
  exact le_iSup₂_of_le (V₁ ∩ V₂) (hV₁.inter hV₂) le_rfl

/-- Shrinking preimage join of `⊤` equals `⊤`. -/
theorem pullbackShrink_univ {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] (f : X → Y) :
    (⨆ (V : Set Y) (_ : CoverStronglyRatherBelow V (⊤ : Set Y)),
      coverLocalePrincipal (f ⁻¹' V)) = ⊤ :=
  eq_top_iff.mpr <| by
    refine le_iSup₂_of_le Set.univ (CoverStronglyRatherBelow.univ_right Set.univ) ?_
    rw [preimage_univ, coverLocalePrincipal_univ]

/-- Shrinking preimage joins respect `(precoverMeetCoverage Y).rel` along a cover map into a
strongly regular cover space. -/
theorem pullbackShrink_rel {X : Type u} {Y : Type v}
    [PrecoverSpace X] [CoverSpace Y] [IsStronglyRegularCover Y] {f : X → Y} (hf : IsCoverMap f)
    ⦃U : Set Y⦄ ⦃W : Set (Set Y)⦄ (hrel : (precoverMeetCoverage Y).rel U W) :
    (⨆ (V : Set Y) (_ : CoverStronglyRatherBelow V U), coverLocalePrincipal (f ⁻¹' V)) ≤
      ⨆ B ∈ W, ⨆ (V : Set Y) (_ : CoverStronglyRatherBelow V B),
        coverLocalePrincipal (f ⁻¹' V) := by
  rcases hrel with ⟨C, hC, rfl⟩ | rfl | ⟨rfl, rfl⟩
  · refine iSup₂_le fun V hVU ↦ ?_
    have hC' : IsCauchyCover ((fun B' : Set Y ↦ f ⁻¹' B') ''
        {B' : Set Y | ∃ B ∈ C, CoverStronglyRatherBelow B' B}) := hf hC.stronglyRatherBelow
    rw [coverLocalePrincipal_eq_biSup_inter_of_isCauchyCover hC' (f ⁻¹' V), iSup_image]
    refine iSup₂_le fun B' ⟨B, hBC, hB'B⟩ ↦ ?_
    rw [← preimage_inter]
    exact le_iSup₂_of_le (U ∩ B) (mem_image_of_mem _ hBC)
      (le_iSup₂_of_le (V ∩ B') (hVU.inter hB'B) le_rfl)
  · refine iSup₂_le fun V hVU ↦ ?_
    have hC₁ : IsCauchyCover {B : Set Y |
        ∃ D ∈ ({Vᶜ, U} : Set (Set Y)), CoverStronglyRatherBelow B D} :=
      (coverStronglyRatherBelow_iff.mp hVU).stronglyRatherBelow
    have hC₂ : IsCauchyCover ((fun A : Set Y ↦ f ⁻¹' A) ''
        {A : Set Y | ∃ B ∈ {B : Set Y |
          ∃ D ∈ ({Vᶜ, U} : Set (Set Y)), CoverStronglyRatherBelow B D},
            CoverStronglyRatherBelow A B}) := hf hC₁.stronglyRatherBelow
    rw [coverLocalePrincipal_eq_biSup_inter_of_isCauchyCover hC₂ (f ⁻¹' V), iSup_image]
    refine iSup₂_le fun A ⟨B, ⟨D, hD, hBD⟩, hAB⟩ ↦ ?_
    rcases hD with rfl | hDU
    · have hdisj : V ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨hyV, hyA⟩ ↦
        (hBD.subset (hAB.subset hyA)) hyV
      rw [← preimage_inter, hdisj, preimage_empty, coverLocalePrincipal_empty]
      exact bot_le
    · rw [mem_singleton_iff.mp hDU] at hBD
      exact (coverLocalePrincipal_mono inter_subset_right).trans
        (le_iSup₂_of_le B hBD (le_iSup₂_of_le A hAB le_rfl))
  · refine iSup₂_le fun V hV ↦ ?_
    rw [subset_empty_iff.mp hV.subset, preimage_empty, coverLocalePrincipal_empty]
    exact bot_le

/-- Frame homomorphism `FrameHom (PrecoverLocaleFrame Y) (PrecoverLocaleFrame X)` induced by a
cover map `f : X → Y` into a strongly regular cover space `Y`. -/
def IsCoverMap.coverLocaleFrameHom {X : Type u} {Y : Type v}
    [PrecoverSpace X] [CoverSpace Y] [IsStronglyRegularCover Y] {f : X → Y} (hf : IsCoverMap f) :
    FrameHom (PrecoverLocaleFrame Y) (PrecoverLocaleFrame X) :=
  CoverageIdeal.liftFrameHomOfTop (cov := precoverMeetCoverage Y)
    (fun U ↦ ⨆ (V : Set Y) (_ : CoverStronglyRatherBelow V U), coverLocalePrincipal (f ⁻¹' V))
    (pullbackShrink_inter f) (pullbackShrink_univ f) (pullbackShrink_rel hf)

/-- Action of `IsCoverMap.coverLocaleFrameHom` on principal opens `[U]`. -/
@[simp] theorem IsCoverMap.coverLocaleFrameHom_principal {X : Type u} {Y : Type v}
    [PrecoverSpace X] [CoverSpace Y] [IsStronglyRegularCover Y] {f : X → Y} (hf : IsCoverMap f)
    (U : Set Y) :
    hf.coverLocaleFrameHom (coverLocalePrincipal U) =
      ⨆ (V : Set Y) (_ : CoverStronglyRatherBelow V U), coverLocalePrincipal (f ⁻¹' V) :=
  CoverageIdeal.liftFrameHomOfTop_principal (cov := precoverMeetCoverage Y) _ _ _ _ U

/-- When `V` is strongly rather below `U`, `[f ⁻¹' V] ≤ hf.coverLocaleFrameHom [U]`. -/
theorem IsCoverMap.coverLocalePrincipal_preimage_le_coverLocaleFrameHom {X : Type u} {Y : Type v}
    [PrecoverSpace X] [CoverSpace Y] [IsStronglyRegularCover Y] {f : X → Y} (hf : IsCoverMap f)
    {V U : Set Y} (hVU : CoverStronglyRatherBelow V U) :
    coverLocalePrincipal (f ⁻¹' V) ≤ hf.coverLocaleFrameHom (coverLocalePrincipal U) := by
  rw [hf.coverLocaleFrameHom_principal]; exact le_iSup₂_of_le V hVU le_rfl

/-- Upper bound `hf.coverLocaleFrameHom [U] ≤ [f ⁻¹' U]` on principal opens. -/
theorem IsCoverMap.coverLocaleFrameHom_principal_le {X : Type u} {Y : Type v}
    [PrecoverSpace X] [CoverSpace Y] [IsStronglyRegularCover Y] {f : X → Y} (hf : IsCoverMap f)
    (U : Set Y) :
    hf.coverLocaleFrameHom (coverLocalePrincipal U) ≤ coverLocalePrincipal (f ⁻¹' U) := by
  rw [hf.coverLocaleFrameHom_principal]
  exact iSup₂_le fun _ hVU ↦ coverLocalePrincipal_mono (preimage_mono hVU.subset)

/-- Identity functoriality of `IsCoverMap.coverLocaleFrameHom`. -/
@[simp] theorem coverLocaleFrameHom_id (X : Type u) [CoverSpace X] [IsStronglyRegularCover X] :
    (isCoverMap_id X).coverLocaleFrameHom = FrameHom.id (PrecoverLocaleFrame X) := by
  refine CoverageIdeal.frameHom_ext fun U ↦ ?_
  rw [← coverLocalePrincipal_def, IsCoverMap.coverLocaleFrameHom_principal, FrameHom.id_apply]
  simp only [preimage_id]
  exact (coverLocalePrincipal_eq_biSup_coverStronglyRatherBelow U).symm

/-- Composition functoriality of `IsCoverMap.coverLocaleFrameHom`. -/
theorem IsCoverMap.coverLocaleFrameHom_comp {X : Type u} {Y : Type v} {Z : Type w}
    [PrecoverSpace X] [CoverSpace Y] [IsStronglyRegularCover Y]
    [CoverSpace Z] [IsStronglyRegularCover Z] {g : Y → Z} {f : X → Y}
    (hg : IsCoverMap g) (hf : IsCoverMap f) :
    (hg.comp hf).coverLocaleFrameHom = hf.coverLocaleFrameHom.comp hg.coverLocaleFrameHom := by
  refine CoverageIdeal.frameHom_ext fun W ↦ ?_
  rw [← coverLocalePrincipal_def]
  change (hg.comp hf).coverLocaleFrameHom (coverLocalePrincipal W) =
    hf.coverLocaleFrameHom (hg.coverLocaleFrameHom (coverLocalePrincipal W))
  rw [IsCoverMap.coverLocaleFrameHom_principal, IsCoverMap.coverLocaleFrameHom_principal,
    map_iSup₂]
  refine le_antisymm ?_ (iSup₂_le fun U hUW ↦ ?_)
  · refine iSup₂_le fun V hVW ↦ ?_
    have hC₁ : IsCauchyCover {B : Set Z |
        ∃ D ∈ ({Vᶜ, W} : Set (Set Z)), CoverStronglyRatherBelow B D} :=
      (coverStronglyRatherBelow_iff.mp hVW).stronglyRatherBelow
    have hC₂ : IsCauchyCover ((fun A : Set Z ↦ (g ∘ f) ⁻¹' A) ''
        {A : Set Z | ∃ B ∈ {B : Set Z |
          ∃ D ∈ ({Vᶜ, W} : Set (Set Z)), CoverStronglyRatherBelow B D},
            CoverStronglyRatherBelow A B}) := (hg.comp hf) hC₁.stronglyRatherBelow
    rw [coverLocalePrincipal_eq_biSup_inter_of_isCauchyCover hC₂ ((g ∘ f) ⁻¹' V), iSup_image]
    refine iSup₂_le fun A ⟨B, ⟨D, hD, hBD⟩, hAB⟩ ↦ ?_
    rcases hD with rfl | hDW
    · have hdisj : V ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨hzV, hzA⟩ ↦
        (hBD.subset (hAB.subset hzA)) hzV
      rw [← preimage_inter, hdisj, preimage_empty, coverLocalePrincipal_empty]
      exact bot_le
    · rw [mem_singleton_iff.mp hDW] at hBD
      refine (coverLocalePrincipal_mono inter_subset_right).trans (le_iSup₂_of_le B hBD ?_)
      rw [IsCoverMap.coverLocaleFrameHom_principal]
      exact le_iSup₂_of_le (g ⁻¹' A) (hg.coverStronglyRatherBelow_preimage hAB) le_rfl
  · rw [IsCoverMap.coverLocaleFrameHom_principal]
    exact iSup₂_le fun V hVU ↦ (coverLocalePrincipal_mono (preimage_mono hVU.subset)).trans
      (le_iSup₂_of_le U hUW le_rfl)

/-- Bundled `CoverMap` wrapper for `IsCoverMap.coverLocaleFrameHom`. -/
def CoverMap.coverLocaleFrameHom {X : Type u} {Y : Type v}
    [PrecoverSpace X] [CoverSpace Y] [IsStronglyRegularCover Y] (f : CoverMap X Y) :
    FrameHom (PrecoverLocaleFrame Y) (PrecoverLocaleFrame X) :=
  f.isCoverMap.coverLocaleFrameHom

/-- Covariant locale functor `StrongRegCovCat.{u} ⥤ Locale.{u}` sending `X` to `CoverLocale X`. -/
def strongRegCovToLocale : StrongRegCovCat.{u} ⥤ Locale.{u} where
  obj X := CoverLocale X.obj
  map f := (Frm.ofHom (CoverMap.coverLocaleFrameHom f.hom.hom)).op
  map_id X := by
    change (Frm.ofHom (isCoverMap_id X.obj).coverLocaleFrameHom).op =
      𝟙 (op (Frm.of (PrecoverLocaleFrame X.obj)))
    rw [coverLocaleFrameHom_id, Frm.ofHom_id, op_id]
  map_comp f g := by
    change (Frm.ofHom (g.hom.hom.isCoverMap.comp f.hom.hom.isCoverMap).coverLocaleFrameHom).op =
      (Frm.ofHom (CoverMap.coverLocaleFrameHom f.hom.hom)).op ≫
        (Frm.ofHom (CoverMap.coverLocaleFrameHom g.hom.hom)).op
    rw [IsCoverMap.coverLocaleFrameHom_comp, Frm.ofHom_comp, op_comp]; rfl

/-- Frame homomorphism `PrecoverLocaleFrame Y → PrecoverLocaleFrame X` induced by any precover
equivalence `e : CoverEquiv X Y`, sending `[U]` directly to `[e ⁻¹' U]`. -/
def CoverEquiv.coverLocaleFrameHom {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] (e : CoverEquiv X Y) :
    FrameHom (PrecoverLocaleFrame Y) (PrecoverLocaleFrame X) :=
  CoverageIdeal.liftFrameHomOfTop (cov := precoverMeetCoverage Y)
    (fun U ↦ coverLocalePrincipal (e ⁻¹' U))
    (fun U V ↦ by rw [preimage_inter, coverLocalePrincipal_inter])
    (by rw [top_eq_univ, preimage_univ, coverLocalePrincipal_univ])
    (by
      intro U W hrel
      have hcoe : (e.toFun : X → Y) = ⇑e := rfl
      have hcoesymm : (e.symm.toFun : Y → X) = ⇑e.symm := rfl
      rcases hrel with ⟨C, hC, rfl⟩ | rfl | ⟨rfl, rfl⟩
      · have hC' : IsCauchyCover ((fun V ↦ ⇑e ⁻¹' V) '' C) := by
          simpa only [hcoe] using e.isCoverMap_toFun hC
        rw [coverLocalePrincipal_eq_biSup_inter_of_isCauchyCover hC' (e ⁻¹' U),
          iSup_image, iSup_image]
        exact le_of_eq (by simp only [preimage_inter])
      · rw [coverLocalePrincipal_eq_biSup_coverStronglyRatherBelow (e ⁻¹' U)]
        refine iSup₂_le fun V hV ↦ ?_
        have hV' : CoverStronglyRatherBelow (e.symm ⁻¹' V) U := by
          have h := e.symm.isCoverMap_toFun.coverStronglyRatherBelow_preimage hV
          rw [hcoesymm] at h
          have hpre : e.symm ⁻¹' (e ⁻¹' U) = U := by ext y; simp
          rwa [hpre] at h
        have hpreV : e ⁻¹' (e.symm ⁻¹' V) = V := by ext x; simp
        exact hpreV ▸ le_iSup₂_of_le (e.symm ⁻¹' V) hV' le_rfl
      · rw [preimage_empty, coverLocalePrincipal_empty]; exact bot_le)

/-- `CoverEquiv.coverLocaleFrameHom` sends `[U]` to `[e ⁻¹' U]`. -/
@[simp] theorem CoverEquiv.coverLocaleFrameHom_principal {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] (e : CoverEquiv X Y) (U : Set Y) :
    e.coverLocaleFrameHom (coverLocalePrincipal U) = coverLocalePrincipal (e ⁻¹' U) :=
  CoverageIdeal.liftFrameHomOfTop_principal (cov := precoverMeetCoverage Y) _ _ _ _ U

/-- Left-inverse identity for `CoverEquiv.coverLocaleFrameHom`. -/
@[simp] theorem CoverEquiv.symm_coverLocaleFrameHom_comp {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] (e : CoverEquiv X Y) :
    e.symm.coverLocaleFrameHom.comp e.coverLocaleFrameHom =
      FrameHom.id (PrecoverLocaleFrame Y) := by
  refine CoverageIdeal.frameHom_ext fun U ↦ ?_
  rw [← coverLocalePrincipal_def]
  change e.symm.coverLocaleFrameHom (e.coverLocaleFrameHom (coverLocalePrincipal U)) =
    coverLocalePrincipal U
  rw [e.coverLocaleFrameHom_principal, e.symm.coverLocaleFrameHom_principal]
  congr 1; ext y; simp

/-- Order isomorphism `PrecoverLocaleFrame Y ≃o PrecoverLocaleFrame X` induced by a precover
equivalence `e : CoverEquiv X Y`. -/
def CoverEquiv.coverLocaleFrameOrderIso {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] (e : CoverEquiv X Y) :
    PrecoverLocaleFrame Y ≃o PrecoverLocaleFrame X where
  toFun := e.coverLocaleFrameHom
  invFun := e.symm.coverLocaleFrameHom
  left_inv I := DFunLike.congr_fun e.symm_coverLocaleFrameHom_comp I
  right_inv I := DFunLike.congr_fun e.symm.symm_coverLocaleFrameHom_comp I
  map_rel_iff' {I J} :=
    ⟨fun h ↦ by
      have h' : e.symm.coverLocaleFrameHom (e.coverLocaleFrameHom I) ≤
          e.symm.coverLocaleFrameHom (e.coverLocaleFrameHom J) :=
        OrderHomClass.mono e.symm.coverLocaleFrameHom h
      have hI : e.symm.coverLocaleFrameHom (e.coverLocaleFrameHom I) = I :=
        DFunLike.congr_fun e.symm_coverLocaleFrameHom_comp I
      have hJ : e.symm.coverLocaleFrameHom (e.coverLocaleFrameHom J) = J :=
        DFunLike.congr_fun e.symm_coverLocaleFrameHom_comp J
      rwa [hI, hJ] at h',
    fun h ↦ OrderHomClass.mono e.coverLocaleFrameHom h⟩

/-- Locale isomorphism `CoverLocale X ≅ CoverLocale Y` induced by a precover equivalence
`e : CoverEquiv X Y`. -/
def CoverEquiv.coverLocaleIso {X Y : Type u} [PrecoverSpace X] [PrecoverSpace Y]
    (e : CoverEquiv X Y) : CoverLocale X ≅ CoverLocale Y :=
  (Frm.Iso.mk e.coverLocaleFrameOrderIso).op

end Functoriality

/-! ### Cauchy-cover, top-join, and point-neighborhood characterizations in $L(X)$ -/

section StronglyRegularCoverLocale
variable {X : Type u} [CoverSpace X] [IsStronglyRegularCover X]

/-- Constructive induction on `CoverageClosure (precoverMeetCoverage X)`: if `U'` is strongly
rather below `U` and `U` is covered by `S` in `precoverMeetCoverage X`, then `{U'ᶜ} ∪ S` is a
Cauchy cover of `X`. -/
theorem CoverageClosure.isCauchyCover_compl_union {U : Set X} {S : Set (Set X)}
    (hcov : CoverageClosure (precoverMeetCoverage X) U S) :
    ∀ ⦃U' : Set X⦄, CoverStronglyRatherBelow U' U → IsCauchyCover ({U'ᶜ} ∪ S) := by
  induction hcov with
  | @of_rel U S hrel =>
    intro U' hU'U
    rcases hrel with ⟨C, hC, rfl⟩ | rfl | ⟨rfl, rfl⟩
    · refine ((coverStronglyRatherBelow_iff.mp hU'U).inter hC).of_refines ?_
      rintro _ ⟨A, hA, V, hVC, rfl⟩
      rcases hA with rfl | hAU
      · exact ⟨U'ᶜ, Or.inl rfl, inter_subset_left⟩
      · rw [mem_singleton_iff.mp hAU]
        exact ⟨U ∩ V, Or.inr (mem_image_of_mem _ hVC), Subset.rfl⟩
    · refine (coverStronglyRatherBelow_iff.mp hU'U).stronglyRatherBelow.of_refines ?_
      rintro W ⟨A, hA, hWA⟩
      rcases hA with rfl | hAU
      · exact ⟨U'ᶜ, Or.inl rfl, hWA.subset⟩
      · rw [mem_singleton_iff.mp hAU] at hWA
        exact ⟨W, Or.inr hWA, Subset.rfl⟩
    · rw [subset_empty_iff.mp hU'U.subset]
      exact isCauchyCover_of_univ_mem (Or.inl compl_empty.symm)
  | @of_mem U S hUS =>
    intro U' hU'U
    refine (coverStronglyRatherBelow_iff.mp hU'U).mono fun A hA ↦ ?_
    rcases hA with rfl | hAU
    · exact Or.inl rfl
    · exact Or.inr ((mem_singleton_iff.mp hAU) ▸ hUS)
  | @of_le U B hUB =>
    intro U' hU'U
    rw [singleton_union]
    exact coverStronglyRatherBelow_iff.mp (hU'U.mono_right hUB)
  | @trans U W S _ _ ihUW ihWS =>
    intro U' hU'U
    have hC₀ : IsCauchyCover ({U'ᶜ} ∪ W) := ihUW hU'U
    let C : Set (Set X) := {U'ᶜ} ∪ {A : Set X | ∃ B ∈ W, CoverStronglyRatherBelow A B}
    have hC : IsCauchyCover C := by
      refine hC₀.stronglyRatherBelow.of_refines ?_
      rintro A ⟨B, hB, hAB⟩
      rcases hB with hBU' | hBW
      · rw [mem_singleton_iff.mp hBU'] at hAB
        exact ⟨U'ᶜ, Or.inl rfl, hAB.subset⟩
      · exact ⟨A, Or.inr ⟨B, hBW, hAB⟩, Subset.rfl⟩
    let D : Set X → Set (Set X) := fun A ↦
      {V : Set X | A = U'ᶜ ∨ (∃ B ∈ W, CoverStronglyRatherBelow A B ∧ V ∈ ({Aᶜ} ∪ S))}
    have hD : ∀ A ∈ C, IsCauchyCover (D A) := by
      rintro A (hAU' | ⟨B, hBW, hAB⟩)
      · rw [mem_singleton_iff.mp hAU']
        exact isCauchyCover_of_univ_mem (Or.inl rfl)
      · exact (ihWS B hBW hAB).mono fun V hV ↦ Or.inr ⟨B, hBW, hAB, hV⟩
    refine (hC.inter_dep hD).of_refines ?_
    rintro _ ⟨A, _, V, hVD, rfl⟩
    rcases hVD with rfl | ⟨_, _, _, hV⟩
    · exact ⟨U'ᶜ, Or.inl rfl, inter_subset_left⟩
    · rcases hV with hVA | hVS
      · rw [mem_singleton_iff.mp hVA, inter_compl_self]
        exact ⟨U'ᶜ, Or.inl rfl, empty_subset _⟩
      · exact ⟨V, Or.inr hVS, inter_subset_right⟩

/-- In a strongly regular cover space `X`, if `U'` is strongly rather below `U` and
`[U] ≤ ⨆ j, [V j]`, then `{U'ᶜ} ∪ Set.range V` is a Cauchy cover of `X`. -/
theorem isCauchyCover_compl_union_range_of_le_iSup {ι : Sort*} {U' U : Set X} {V : ι → Set X}
    (hU'U : CoverStronglyRatherBelow U' U)
    (hle : coverLocalePrincipal U ≤ ⨆ j, coverLocalePrincipal (V j)) :
    IsCauchyCover ({U'ᶜ} ∪ Set.range V) :=
  (coverLocalePrincipal_le_iSup_iff.mp hle).isCauchyCover_compl_union hU'U

/-- Set-indexed version: if `U'` is strongly rather below `U` and `[U] ≤ ⨆ W ∈ S, [W]`, then
`{U'ᶜ} ∪ S` is a Cauchy cover of `X`. -/
theorem isCauchyCover_compl_union_of_le_biSup {U' U : Set X} {S : Set (Set X)}
    (hU'U : CoverStronglyRatherBelow U' U)
    (hle : coverLocalePrincipal U ≤ ⨆ W ∈ S, coverLocalePrincipal W) :
    IsCauchyCover ({U'ᶜ} ∪ S) :=
  (coverLocalePrincipal_le_biSup_iff.mp hle).isCauchyCover_compl_union hU'U

/-- `insert` version: if `U'` is strongly rather below `U` and `[U] ≤ ⨆ W ∈ S, [W]`, then
`insert U'ᶜ S` is a Cauchy cover of `X`. -/
theorem isCauchyCover_insert_compl_of_le_biSup {U' U : Set X} {S : Set (Set X)}
    (hU'U : CoverStronglyRatherBelow U' U)
    (hle : coverLocalePrincipal U ≤ ⨆ W ∈ S, coverLocalePrincipal W) :
    IsCauchyCover (insert U'ᶜ S) := by
  rw [← singleton_union]
  exact isCauchyCover_compl_union_of_le_biSup hU'U hle

/-- In a proper strongly regular cover space `X`, a family `C` of subsets is a Cauchy cover if and
only if `⨆ U ∈ C, [U] = ⊤` in `PrecoverLocaleFrame X`. -/
theorem isCauchyCover_iff_biSup_coverLocalePrincipal_eq_top [IsProperPrecover X]
    {C : Set (Set X)} :
    IsCauchyCover C ↔ (⨆ U ∈ C, coverLocalePrincipal U) = ⊤ := by
  refine ⟨biSup_coverLocalePrincipal_eq_top_of_isCauchyCover, fun htop ↦ ?_⟩
  have hle : coverLocalePrincipal (Set.univ : Set X) ≤ ⨆ U ∈ C, coverLocalePrincipal U := by
    rw [coverLocalePrincipal_univ, htop]
  have hcov : IsCauchyCover ({(Set.univ : Set X)ᶜ} ∪ C) :=
    isCauchyCover_compl_union_of_le_biSup (CoverStronglyRatherBelow.univ_right Set.univ) hle
  rw [compl_univ, union_comm] at hcov
  exact hcov.of_union_singleton_empty

/-- `sSup` image version of `isCauchyCover_iff_biSup_coverLocalePrincipal_eq_top`. -/
theorem isCauchyCover_iff_sSup_image_coverLocalePrincipal_eq_top [IsProperPrecover X]
    {C : Set (Set X)} :
    IsCauchyCover C ↔ sSup (coverLocalePrincipal '' C) = ⊤ := by
  rw [sSup_image, isCauchyCover_iff_biSup_coverLocalePrincipal_eq_top]

/-- Point-neighborhood join property in a strongly regular cover space: if `U` is a cover
neighborhood of `x` and `[U] ≤ ⨆ j, [V j]`, then `V j` is a cover neighborhood of `x` for some
`j`. -/
theorem exists_isCoverNhds_of_le_iSup_coverLocalePrincipal {ι : Sort*} {x : X} {U : Set X}
    {V : ι → Set X} (hU : IsCoverNhds x U)
    (hle : coverLocalePrincipal U ≤ ⨆ j, coverLocalePrincipal (V j)) :
    ∃ j, IsCoverNhds x (V j) := by
  have hxU : CoverStronglyRatherBelow {x} U := isCoverNhds_iff_singleton_stronglyRatherBelow.mp hU
  have hcov : IsCauchyCover ({{x}ᶜ} ∪ Set.range V) :=
    isCauchyCover_compl_union_range_of_le_iSup hxU hle
  obtain ⟨W, ⟨B, hB, hWB⟩, hxW⟩ := hcov.ratherBelow.exists_mem x
  rcases hB with hBcompl | ⟨j, rfl⟩
  · rw [mem_singleton_iff.mp hBcompl] at hWB
    exact False.elim ((hWB.subset hxW) (mem_singleton x))
  · exact ⟨j, isCoverNhds_def x (V j) ▸ hWB.mono_left (singleton_subset_iff.mpr hxW)⟩

/-- Set-indexed version of `exists_isCoverNhds_of_le_iSup_coverLocalePrincipal`. -/
theorem exists_isCoverNhds_of_le_biSup_coverLocalePrincipal {x : X} {U : Set X}
    {S : Set (Set X)} (hU : IsCoverNhds x U)
    (hle : coverLocalePrincipal U ≤ ⨆ W ∈ S, coverLocalePrincipal W) :
    ∃ W ∈ S, IsCoverNhds x W := by
  have hle' : coverLocalePrincipal U ≤ ⨆ W : S, coverLocalePrincipal (W : Set X) := by
    simpa only [iSup_subtype] using hle
  obtain ⟨⟨W, hWS⟩, hW⟩ := exists_isCoverNhds_of_le_iSup_coverLocalePrincipal hU hle'
  exact ⟨W, hWS, hW⟩

end StronglyRegularCoverLocale

/-! ### Generating sets for strongly regular cover spaces and join generation of $L(X)$ -/

section GeneratingSets

/-- A family `G` of subsets of a cover space `X` generates `X` if `X` admits a strongly regular
precover base `B` generating `PrecoverSpace.cauchyCovers` such that every basic cover in `B` is
refined by a Cauchy cover consisting entirely of members of `G`. -/
def GeneratesCoverSpace {X : Type u} [CoverSpace X] (G : Set (Set X)) : Prop :=
  ∃ B : PrecoverBase X,
    PrecoverSpace.cauchyCovers (X := X) = precoverClosure (B : Set (Set (Set X))) ∧
      B.IsStronglyRegular ∧
      ∀ C ∈ B, ∃ D : Set (Set X), IsCauchyCover D ∧ D ⊆ G ∧ Refines D C

/-- Definitional equality for `GeneratesCoverSpace`. -/
theorem generatesCoverSpace_def {X : Type u} [CoverSpace X] (G : Set (Set X)) :
    GeneratesCoverSpace G =
      (∃ B : PrecoverBase X,
        PrecoverSpace.cauchyCovers (X := X) = precoverClosure (B : Set (Set (Set X))) ∧
          B.IsStronglyRegular ∧
          ∀ C ∈ B, ∃ D : Set (Set X), IsCauchyCover D ∧ D ⊆ G ∧ Refines D C) := rfl

/-- Unfolding equivalence for `GeneratesCoverSpace`. -/
theorem generatesCoverSpace_iff {X : Type u} [CoverSpace X] {G : Set (Set X)} :
    GeneratesCoverSpace G ↔
      ∃ B : PrecoverBase X,
        PrecoverSpace.cauchyCovers (X := X) = precoverClosure (B : Set (Set (Set X))) ∧
          B.IsStronglyRegular ∧
          ∀ C ∈ B, ∃ D : Set (Set X), IsCauchyCover D ∧ D ⊆ G ∧ Refines D C := Iff.rfl

/-- Every cover space admitting a generating family `GeneratesCoverSpace G` is strongly regular. -/
theorem GeneratesCoverSpace.isStronglyRegularCover {X : Type u} [CoverSpace X] {G : Set (Set X)}
    (hG : GeneratesCoverSpace G) : IsStronglyRegularCover X := by
  obtain ⟨B, hB_eq, hB_reg, _⟩ := hG
  exact isStronglyRegularCover_of_precoverBase hB_eq hB_reg

/-- Enlarging a generating family preserves `GeneratesCoverSpace`. -/
theorem GeneratesCoverSpace.mono {X : Type u} [CoverSpace X] {G G' : Set (Set X)}
    (hG : GeneratesCoverSpace G) (hGG' : G ⊆ G') : GeneratesCoverSpace G' := by
  obtain ⟨B, hB_eq, hB_reg, hB_ref⟩ := hG
  refine ⟨B, hB_eq, hB_reg, fun C hCB ↦ ?_⟩
  obtain ⟨D, hD, hDG, href⟩ := hB_ref C hCB
  exact ⟨D, hD, hDG.trans hGG', href⟩

/-- For any pseudometric space `X`, `CoverSpace.ofPseudoMetric X` is generated by its open metric
balls `{Metric.ball x ε | x : X, 0 < ε}`. -/
theorem generatesCoverSpace_openBalls_ofPseudoMetric (X : Type u) [PseudoMetricSpace X] :
    @GeneratesCoverSpace X (CoverSpace.ofPseudoMetric X)
      {U : Set X | ∃ (x : X) (ε : ℝ), 0 < ε ∧ U = Metric.ball x ε} := by
  refine ⟨(UniformCoverStructure.ofPseudoMetricSpace X).toPrecoverBase, rfl,
    UniformCoverStructure.isStronglyRegular_toPrecoverBase_ofPseudoMetricSpace X, ?_⟩
  rintro C ⟨ε, hε, href⟩
  let D : Set (Set X) := Set.range fun x : X ↦ Metric.ball x ε
  have hDB : D ∈ (UniformCoverStructure.ofPseudoMetricSpace X).toPrecoverBase :=
    ⟨ε, hε, Refines.refl D⟩
  exact ⟨D, subset_precoverClosure _ hDB,
    by rintro _ ⟨x, rfl⟩; exact ⟨x, ε, hε, rfl⟩, href⟩

/-- Every metric cover space `MetricCover X` is generated by the family of open metric balls. -/
theorem generatesCoverSpace_openBalls (X : Type u) [PseudoMetricSpace X] :
    GeneratesCoverSpace
      {U : Set (MetricCover X) | ∃ (x : X) (ε : ℝ), 0 < ε ∧ U = Metric.ball x ε} :=
  generatesCoverSpace_openBalls_ofPseudoMetric X

/-- The cover space `ℝ` is generated by open intervals `Set.Ioo (a : ℝ) (b : ℝ)` with rational
endpoints `a < b`. -/
theorem generatesCoverSpace_ratIoo_real :
    GeneratesCoverSpace {U : Set ℝ | ∃ a b : ℚ, a < b ∧ U = Set.Ioo (a : ℝ) (b : ℝ)} := by
  refine ⟨(UniformCoverStructure.ofPseudoMetricSpace ℝ).toPrecoverBase, rfl,
    UniformCoverStructure.isStronglyRegular_toPrecoverBase_ofPseudoMetricSpace ℝ, ?_⟩
  rintro C ⟨ε, hε, href⟩
  let D : Set (Set ℝ) :=
    {U : Set ℝ | ∃ a b : ℚ, a < b ∧ (b : ℝ) - (a : ℝ) < 2 * ε ∧ U = Set.Ioo (a : ℝ) (b : ℝ)}
  have hDcov : IsCauchyCover D := by
    have hball : IsCauchyCover (Set.range fun x : ℝ ↦ Metric.ball x (ε / 3)) :=
      subset_precoverClosure _ ⟨ε / 3, by linarith, Refines.refl _⟩
    refine hball.of_refines ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (show x - 2 * ε / 3 < x - ε / 3 by linarith)
    obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (show x + ε / 3 < x + 2 * ε / 3 by linarith)
    have hab : a < b := Rat.cast_lt.mp (by linarith : (a : ℝ) < (b : ℝ))
    refine ⟨Set.Ioo (a : ℝ) (b : ℝ), ⟨a, b, hab, by linarith, rfl⟩, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    exact ⟨by linarith, by linarith⟩
  have hDsub : D ⊆ {U : Set ℝ | ∃ a b : ℚ, a < b ∧ U = Set.Ioo (a : ℝ) (b : ℝ)} := by
    rintro _ ⟨a, b, hab, _, rfl⟩; exact ⟨a, b, hab, rfl⟩
  have hDref : Refines D C := by
    rintro _ ⟨a, b, _, hwidth, rfl⟩
    let mid : ℝ := ((a : ℝ) + (b : ℝ)) / 2
    obtain ⟨W, hWC, hWsub⟩ := href (mem_range_self mid)
    refine ⟨W, hWC, fun y ⟨hya, hyb⟩ ↦ hWsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  exact ⟨D, hDcov, hDsub, hDref⟩

/-- If `B` is a strongly regular precover base generating the Cauchy covers of `X`, then for every
`U : Set X`, `[U] = ⨆ (V) (_ : B.StronglyRatherBelow V U), [V]` in `PrecoverLocaleFrame X`. -/
theorem coverLocalePrincipal_eq_biSup_base_stronglyRatherBelow {X : Type u} [CoverSpace X]
    {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure (B : Set (Set (Set X))))
    (hB : B.IsStronglyRegular) (U : Set X) :
    coverLocalePrincipal U =
      ⨆ (V : Set X) (_ : B.StronglyRatherBelow V U), coverLocalePrincipal V := by
  refine le_antisymm ?_ (iSup₂_le fun _ hVU ↦ coverLocalePrincipal_mono hVU.subset)
  rw [coverLocalePrincipal_eq_biSup_coverStronglyRatherBelow U]
  refine iSup₂_le fun V hVU ↦ ?_
  have hmem : ({Vᶜ, U} : Set (Set X)) ∈ precoverClosure (B : Set (Set (Set X))) := by
    rw [← hB_eq]; exact coverStronglyRatherBelow_iff.mp hVU
  have hshr : IsCauchyCover
      {W : Set X | ∃ A ∈ ({Vᶜ, U} : Set (Set X)), B.StronglyRatherBelow W A} := by
    rw [← mem_cauchyCovers_iff, hB_eq]
    exact hB.stronglyRatherBelow_mem_precoverClosure hmem
  let C : Set (Set X) := {Vᶜ} ∪ {W : Set X | B.StronglyRatherBelow W U}
  have hC : IsCauchyCover C := by
    refine hshr.of_refines ?_
    rintro W ⟨A, hA, hWA⟩
    rcases hA with rfl | hAU
    · exact ⟨Vᶜ, Or.inl rfl, hWA.subset⟩
    · rw [mem_singleton_iff.mp hAU] at hWA
      exact ⟨W, Or.inr hWA, Subset.rfl⟩
  rw [coverLocalePrincipal_eq_biSup_inter_of_isCauchyCover hC V]
  refine iSup₂_le fun A hAC ↦ ?_
  rcases hAC with hAVc | hAU
  · rw [mem_singleton_iff.mp hAVc, inter_compl_self, coverLocalePrincipal_empty]
    exact bot_le
  · exact (coverLocalePrincipal_mono inter_subset_right).trans (le_iSup₂_of_le A hAU le_rfl)

/-- If `G` generates a cover space `X`, then for every subset `U : Set X`, `[U]` is the join of
`[W]` over all `W ∈ G` with `W ⊆ U`. -/
theorem coverLocalePrincipal_eq_biSup_generatesCoverSpace {X : Type u} [CoverSpace X]
    {G : Set (Set X)} (hG : GeneratesCoverSpace G) (U : Set X) :
    coverLocalePrincipal U = ⨆ W ∈ {W ∈ G | W ⊆ U}, coverLocalePrincipal W := by
  obtain ⟨B, hB_eq, hB_reg, hB_ref⟩ := hG
  refine le_antisymm ?_ (iSup₂_le fun _ hW ↦ coverLocalePrincipal_mono hW.2)
  rw [coverLocalePrincipal_eq_biSup_base_stronglyRatherBelow hB_eq hB_reg U]
  refine iSup₂_le fun V hVU ↦ ?_
  obtain ⟨D, hD, hDG, href⟩ := hB_ref {Vᶜ, U} (PrecoverBase.stronglyRatherBelow_iff.mp hVU)
  let C : Set (Set X) := {Vᶜ} ∪ {W ∈ G | W ⊆ U}
  have hC : IsCauchyCover C := by
    refine hD.of_refines fun W hWD ↦ ?_
    obtain ⟨A, hA, hWA⟩ := href hWD
    rcases hA with rfl | hAU
    · exact ⟨Vᶜ, Or.inl rfl, hWA⟩
    · rw [mem_singleton_iff.mp hAU] at hWA
      exact ⟨W, Or.inr ⟨hDG hWD, hWA⟩, Subset.rfl⟩
  rw [coverLocalePrincipal_eq_biSup_inter_of_isCauchyCover hC V]
  refine iSup₂_le fun A hAC ↦ ?_
  rcases hAC with hAVc | hAG
  · rw [mem_singleton_iff.mp hAVc, inter_compl_self, coverLocalePrincipal_empty]
    exact bot_le
  · exact (coverLocalePrincipal_mono inter_subset_right).trans (le_biSup coverLocalePrincipal hAG)

/-- If `G` generates a cover space `X`, then `PrecoverLocaleFrame X` is generated under joins by
principal opens `[W]` with `W ∈ G`. -/
theorem eq_biSup_generatesCoverSpace {X : Type u} [CoverSpace X] {G : Set (Set X)}
    (hG : GeneratesCoverSpace G) (I : PrecoverLocaleFrame X) :
    I = ⨆ W ∈ {W ∈ G | coverLocalePrincipal W ≤ I}, coverLocalePrincipal W := by
  refine le_antisymm ?_ (iSup₂_le fun _ hW ↦ hW.2)
  conv_lhs => rw [eq_biSup_coverLocalePrincipal I]
  refine iSup₂_le fun U hUI ↦ ?_
  rw [coverLocalePrincipal_eq_biSup_generatesCoverSpace hG U]
  exact iSup₂_le fun _ ⟨hWG, hWU⟩ ↦ le_biSup coverLocalePrincipal
    ⟨hWG, (coverLocalePrincipal_mono hWU).trans (coverLocalePrincipal_le_iff.mpr hUI)⟩

end GeneratingSets

/-! ### Localic reals $\mathbb{R}_l$ and the isomorphism $\mathbb{R}_l \cong L(\mathbb{R})$ -/

/-- Meet-semilattice of formal rational open intervals `(a, b)` (`a < b` in `ℚ`) together with the
formal empty interval. -/
inductive RatIntervalGen : Type
  /-- The formal empty interval `⊥`. -/
  | empty : RatIntervalGen
  /-- A formal nonempty open interval `(a, b)` with rational endpoints `a < b`. -/
  | ioo (a b : ℚ) (h : a < b) : RatIntervalGen

namespace RatIntervalGen

/-- Interpretation of a formal rational interval as a subset of `ℝ`. -/
def toRealSet : RatIntervalGen → Set ℝ
  | .empty => ∅
  | .ioo a b _ => Set.Ioo (a : ℝ) (b : ℝ)

/-- `toRealSet` sends `empty` to `∅`. -/
@[simp] theorem toRealSet_empty : RatIntervalGen.empty.toRealSet = ∅ := rfl

/-- `toRealSet` sends `ioo a b h` to `Set.Ioo (a : ℝ) (b : ℝ)`. -/
@[simp] theorem toRealSet_ioo (a b : ℚ) (h : a < b) :
    (RatIntervalGen.ioo a b h).toRealSet = Set.Ioo (a : ℝ) (b : ℝ) := rfl

/-- Every nonempty rational open interval has a nonempty real interpretation. -/
theorem toRealSet_ioo_nonempty {a b : ℚ} (hab : a < b) :
    (RatIntervalGen.ioo a b hab).toRealSet.Nonempty := by
  have habR : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hab
  exact ⟨((a : ℝ) + (b : ℝ)) / 2, by linarith, by linarith⟩

/-- Endpoint inclusion characterization for `Set.Ioo (a : ℝ) (b : ℝ) ⊆ Set.Ioo (c : ℝ) (d : ℝ)`
when `a < b`. -/
theorem rat_Ioo_subset_rat_Ioo_iff {a b c d : ℚ} (hab : a < b) :
    Set.Ioo (a : ℝ) (b : ℝ) ⊆ Set.Ioo (c : ℝ) (d : ℝ) ↔ c ≤ a ∧ b ≤ d := by
  have habR : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hab
  refine ⟨fun hsub ↦ ⟨?_, ?_⟩, fun ⟨hca, hbd⟩ _ ⟨hax, hxb⟩ ↦
    ⟨(Rat.cast_le.mpr hca).trans_lt hax, hxb.trans_le (Rat.cast_le.mpr hbd)⟩⟩
  · by_contra! hac
    have hacR : (a : ℝ) < (c : ℝ) := Rat.cast_lt.mpr hac
    let x : ℝ := ((a : ℝ) + min (b : ℝ) (c : ℝ)) / 2
    have hmin : (a : ℝ) < min (b : ℝ) (c : ℝ) := lt_min habR hacR
    have hxIoo : x ∈ Set.Ioo (a : ℝ) (b : ℝ) :=
      ⟨by dsimp [x]; linarith, by dsimp [x]; linarith [min_le_left (b : ℝ) (c : ℝ)]⟩
    have hxc : x < (c : ℝ) := by dsimp [x]; linarith [min_le_right (b : ℝ) (c : ℝ)]
    linarith [(hsub hxIoo).1]
  · by_contra! hdb
    have hdbR : (d : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hdb
    let y : ℝ := (max (a : ℝ) (d : ℝ) + (b : ℝ)) / 2
    have hmax : max (a : ℝ) (d : ℝ) < (b : ℝ) := max_lt habR hdbR
    have hyIoo : y ∈ Set.Ioo (a : ℝ) (b : ℝ) :=
      ⟨by dsimp [y]; linarith [le_max_left (a : ℝ) (d : ℝ)], by dsimp [y]; linarith⟩
    have hdy : (d : ℝ) < y := by dsimp [y]; linarith [le_max_right (a : ℝ) (d : ℝ)]
    linarith [(hsub hyIoo).2]

/-- Distinct formal rational intervals map to distinct subsets of `ℝ`. -/
theorem toRealSet_injective : Function.Injective toRealSet := by
  intro I J hIJ
  cases I with
  | empty =>
    cases J with
    | empty => rfl
    | ioo _ _ hcd =>
      obtain ⟨_, hx⟩ := toRealSet_ioo_nonempty hcd
      rw [← hIJ] at hx; exact False.elim hx
  | ioo a b hab =>
    cases J with
    | empty =>
      obtain ⟨_, hx⟩ := toRealSet_ioo_nonempty hab
      rw [hIJ] at hx; exact False.elim hx
    | ioo c d hcd =>
      simp only [toRealSet_ioo] at hIJ
      have h₁ := (rat_Ioo_subset_rat_Ioo_iff hab).mp hIJ.le
      have h₂ := (rat_Ioo_subset_rat_Ioo_iff hcd).mp hIJ.symm.le
      have hac : a = c := le_antisymm h₂.1 h₁.1
      have hbd : b = d := le_antisymm h₁.2 h₂.2
      subst hac; subst hbd; rfl

/-- Binary meet operation on `RatIntervalGen`. -/
def inf : RatIntervalGen → RatIntervalGen → RatIntervalGen
  | .empty, _ => .empty
  | _, .empty => .empty
  | .ioo a b _, .ioo c d _ =>
    if h : max a c < min b d then .ioo (max a c) (min b d) h else .empty

/-- `toRealSet` intertwines `RatIntervalGen.inf` with set intersection in `ℝ`. -/
theorem toRealSet_inf_op (I J : RatIntervalGen) :
    (I.inf J).toRealSet = I.toRealSet ∩ J.toRealSet := by
  cases I with
  | empty => simp [inf]
  | ioo a b _ =>
    cases J with
    | empty => simp [inf]
    | ioo c d _ =>
      simp only [inf, toRealSet_ioo, Ioo_inter_Ioo]
      split_ifs with h
      · simp only [toRealSet_ioo, Rat.cast_max, Rat.cast_min]
      · simp only [toRealSet_empty]
        have hle : (min (b : ℝ) (d : ℝ)) ≤ max (a : ℝ) (c : ℝ) := by
          rw [← Rat.cast_min, ← Rat.cast_max]
          exact Rat.cast_le.mpr (not_lt.mp h)
        symm; refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
        rw [mem_Ioo] at hx; linarith

instance instPartialOrder : PartialOrder RatIntervalGen :=
  PartialOrder.lift toRealSet toRealSet_injective

/-- Order characterization of `RatIntervalGen` via real subset inclusion. -/
theorem le_iff_toRealSet_subset {I J : RatIntervalGen} :
    I ≤ J ↔ I.toRealSet ⊆ J.toRealSet := Iff.rfl

instance instSemilatticeInf : SemilatticeInf RatIntervalGen where
  inf := inf
  inf_le_left I J := by rw [le_iff_toRealSet_subset, toRealSet_inf_op]; exact inter_subset_left
  inf_le_right I J := by rw [le_iff_toRealSet_subset, toRealSet_inf_op]; exact inter_subset_right
  le_inf _ _ _ hIJ hIK := by
    rw [le_iff_toRealSet_subset, toRealSet_inf_op]; exact subset_inter hIJ hIK

instance instOrderBot : OrderBot RatIntervalGen where
  bot := .empty
  bot_le _ := empty_subset _

/-- `⊥` in `RatIntervalGen` is `RatIntervalGen.empty`. -/
@[simp] theorem bot_eq_empty : (⊥ : RatIntervalGen) = .empty := rfl

/-- `toRealSet` sends `⊥` to `∅`. -/
@[simp] theorem toRealSet_bot : (⊥ : RatIntervalGen).toRealSet = ∅ := rfl

/-- `toRealSet` preserves binary meets as intersections. -/
@[simp] theorem toRealSet_inf (I J : RatIntervalGen) :
    (I ⊓ J).toRealSet = I.toRealSet ∩ J.toRealSet := toRealSet_inf_op I J

/-- Explicit rational endpoint characterization of `ioo a b hab ≤ ioo c d hcd`. -/
@[simp] theorem ioo_le_ioo_iff {a b c d : ℚ} (hab : a < b) (hcd : c < d) :
    RatIntervalGen.ioo a b hab ≤ .ioo c d hcd ↔ c ≤ a ∧ b ≤ d := rat_Ioo_subset_rat_Ioo_iff hab

/-- No nonempty rational open interval lies below `empty`. -/
@[simp] theorem ioo_le_empty_iff {a b : ℚ} (hab : a < b) :
    RatIntervalGen.ioo a b hab ≤ .empty ↔ False :=
  ⟨fun h ↦ let ⟨_, hx⟩ := toRealSet_ioo_nonempty hab; h hx, False.elim⟩

end RatIntervalGen

/-- Generating coverage relation on `RatIntervalGen` defining the frame of opens of the locale
$\mathbb{R}_l$ of real numbers. -/
def localicRealCoverageRel (I : RatIntervalGen) (W : Set RatIntervalGen) : Prop :=
  (∃ (a b c d : ℚ) (hab : a < b) (hbc : b < c) (hcd : c < d),
    I = .ioo a d (hab.trans (hbc.trans hcd)) ∧
      W = {.ioo a c (hab.trans hbc), .ioo b d (hbc.trans hcd)}) ∨
    (∃ (a d : ℚ) (had : a < d),
      I = .ioo a d had ∧
        W = {J : RatIntervalGen | ∃ (b c : ℚ) (hbc : b < c),
          a < b ∧ c < d ∧ J = .ioo b c hbc}) ∨
    (I = .empty ∧ W = ∅)

/-- Definitional equality for `localicRealCoverageRel`. -/
theorem localicRealCoverageRel_def (I : RatIntervalGen) (W : Set RatIntervalGen) :
    localicRealCoverageRel I W =
      ((∃ (a b c d : ℚ) (hab : a < b) (hbc : b < c) (hcd : c < d),
        I = .ioo a d (hab.trans (hbc.trans hcd)) ∧
          W = {.ioo a c (hab.trans hbc), .ioo b d (hbc.trans hcd)}) ∨
        (∃ (a d : ℚ) (had : a < d),
          I = .ioo a d had ∧
            W = {J : RatIntervalGen | ∃ (b c : ℚ) (hbc : b < c),
              a < b ∧ c < d ∧ J = .ioo b c hbc}) ∨
        (I = .empty ∧ W = ∅)) := rfl

/-- Unfolding equivalence for `localicRealCoverageRel`. -/
theorem localicRealCoverageRel_iff {I : RatIntervalGen} {W : Set RatIntervalGen} :
    localicRealCoverageRel I W ↔
      (∃ (a b c d : ℚ) (hab : a < b) (hbc : b < c) (hcd : c < d),
        I = .ioo a d (hab.trans (hbc.trans hcd)) ∧
          W = {.ioo a c (hab.trans hbc), .ioo b d (hbc.trans hcd)}) ∨
        (∃ (a d : ℚ) (had : a < d),
          I = .ioo a d had ∧
            W = {J : RatIntervalGen | ∃ (b c : ℚ) (hbc : b < c),
              a < b ∧ c < d ∧ J = .ioo b c hbc}) ∨
        (I = .empty ∧ W = ∅) := Iff.rfl

/-- The `MeetCoverage` on `RatIntervalGen` presenting the locale $\mathbb{R}_l$ of real numbers. -/
def localicRealCoverage : MeetCoverage RatIntervalGen where
  rel := localicRealCoverageRel
  le_of_mem _ _ hrel K hKW := by
    rcases hrel with ⟨a, b, c, d, hab, hbc, hcd, rfl, rfl⟩ | ⟨a, d, _, rfl, rfl⟩ | ⟨_, rfl⟩
    · rcases hKW with rfl | hKbd
      · exact (RatIntervalGen.ioo_le_ioo_iff _ _).mpr ⟨le_rfl, hcd.le⟩
      · rw [mem_singleton_iff.mp hKbd]
        exact (RatIntervalGen.ioo_le_ioo_iff _ _).mpr ⟨hab.le, le_rfl⟩
    · rcases hKW with ⟨b, c, hbc, hab, hcd, rfl⟩
      exact (RatIntervalGen.ioo_le_ioo_iff _ _).mpr ⟨hab.le, hcd.le⟩
    · exact False.elim hKW
  pullback _ J _ hrel hJI := by
    cases J with
    | empty => exact ⟨∅, Or.inr (Or.inr ⟨rfl, rfl⟩), fun _ h ↦ False.elim h⟩
    | ioo p q hpq =>
      rcases hrel with ⟨a, b, c, d, hab, hbc, hcd, rfl, rfl⟩ |
          ⟨a, d, had, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨hap, hqd⟩ := (RatIntervalGen.ioo_le_ioo_iff hpq _).mp hJI
        rcases le_or_gt q c with hqc | hcq
        · refine ⟨{K : RatIntervalGen | ∃ (u v : ℚ) (huv : u < v),
              p < u ∧ v < q ∧ K = .ioo u v huv},
            Or.inr (Or.inl ⟨p, q, hpq, rfl, rfl⟩), ?_⟩
          rintro _ ⟨u, v, huv, hpu, hvq, rfl⟩
          exact ⟨.ioo a c (hab.trans hbc), Or.inl rfl,
            (RatIntervalGen.ioo_le_ioo_iff _ _).mpr ⟨hap.trans hpu.le, hvq.le.trans hqc⟩⟩
        · rcases le_or_gt b p with hbp | hpb
          · refine ⟨{K : RatIntervalGen | ∃ (u v : ℚ) (huv : u < v),
                p < u ∧ v < q ∧ K = .ioo u v huv},
              Or.inr (Or.inl ⟨p, q, hpq, rfl, rfl⟩), ?_⟩
            rintro _ ⟨u, v, huv, hpu, hvq, rfl⟩
            exact ⟨.ioo b d (hbc.trans hcd), Or.inr rfl,
              (RatIntervalGen.ioo_le_ioo_iff _ _).mpr ⟨hbp.trans hpu.le, hvq.le.trans hqd⟩⟩
          · have hpq' : p < q := hpb.trans (hbc.trans hcq)
            have hEq : RatIntervalGen.ioo p q hpq = .ioo p q hpq' := rfl
            refine ⟨{.ioo p c (hpb.trans hbc), .ioo b q (hbc.trans hcq)},
              Or.inl ⟨p, b, c, q, hpb, hbc, hcq, hEq, rfl⟩, ?_⟩
            rintro K (rfl | hKbq)
            · exact ⟨.ioo a c (hab.trans hbc), Or.inl rfl,
                (RatIntervalGen.ioo_le_ioo_iff _ _).mpr ⟨hap, le_rfl⟩⟩
            · rw [mem_singleton_iff.mp hKbq]
              exact ⟨.ioo b d (hbc.trans hcd), Or.inr rfl,
                (RatIntervalGen.ioo_le_ioo_iff _ _).mpr ⟨le_rfl, hqd⟩⟩
      · obtain ⟨hap, hqd⟩ := (RatIntervalGen.ioo_le_ioo_iff hpq had).mp hJI
        refine ⟨{K : RatIntervalGen | ∃ (u v : ℚ) (huv : u < v),
            p < u ∧ v < q ∧ K = .ioo u v huv},
          Or.inr (Or.inl ⟨p, q, hpq, rfl, rfl⟩), ?_⟩
        rintro _ ⟨u, v, huv, hpu, hvq, rfl⟩
        exact ⟨.ioo u v huv, ⟨u, v, huv, hap.trans_lt hpu, hvq.trans_le hqd, rfl⟩, le_rfl⟩
      · exact False.elim ((RatIntervalGen.ioo_le_empty_iff hpq).mp hJI)

/-- Characterization of `localicRealCoverage.rel`. -/
@[simp] theorem localicRealCoverage_rel (I : RatIntervalGen) (W : Set RatIntervalGen) :
    localicRealCoverage.rel I W ↔ localicRealCoverageRel I W := Iff.rfl
/-- The frame of opens of the locale $\mathbb{R}_l$ of real numbers. -/
abbrev LocalicRealFrame : Type := CoverageIdeal localicRealCoverage
/-- The locale $\mathbb{R}_l$ of real numbers. -/
def LocalicRealLocale : Locale.{0} := localicRealCoverage.toLocale
/-- Definitional equality for `LocalicRealLocale`. -/
theorem localicRealLocale_def : LocalicRealLocale = localicRealCoverage.toLocale := rfl
/-- Underlying frame carrier of `LocalicRealLocale`. -/
@[simp] theorem coe_localicRealLocale : ↥LocalicRealLocale = LocalicRealFrame := rfl
/-- Principal open in `LocalicRealFrame` generated by `I : RatIntervalGen`. -/
def localicRealPrincipal (I : RatIntervalGen) : LocalicRealFrame :=
  CoverageIdeal.principal localicRealCoverage I
/-- Definitional equality for `localicRealPrincipal`. -/
theorem localicRealPrincipal_def (I : RatIntervalGen) :
    localicRealPrincipal I = CoverageIdeal.principal localicRealCoverage I := rfl
/-- Principal open `[(a, b)]` in `LocalicRealFrame` for rational endpoints `a < b`. -/
def localicRealInterval (a b : ℚ) (h : a < b) : LocalicRealFrame :=
  localicRealPrincipal (.ioo a b h)
/-- Definitional equality for `localicRealInterval`. -/
theorem localicRealInterval_def (a b : ℚ) (h : a < b) :
    localicRealInterval a b h = localicRealPrincipal (.ioo a b h) := rfl
/-- Monotonicity of `localicRealPrincipal`. -/
theorem localicRealPrincipal_mono : Monotone localicRealPrincipal :=
  CoverageIdeal.principal_mono localicRealCoverage
/-- `RatIntervalGen.empty` maps to `⊥` in `LocalicRealFrame`. -/
@[simp] theorem localicRealPrincipal_empty : localicRealPrincipal .empty = ⊥ :=
  CoverageIdeal.principal_eq_bot_of_rel_empty (Or.inr (Or.inr ⟨rfl, rfl⟩))
/-- `localicRealPrincipal` preserves binary meets. -/
@[simp] theorem localicRealPrincipal_inf (I J : RatIntervalGen) :
    localicRealPrincipal (I ⊓ J) = localicRealPrincipal I ⊓ localicRealPrincipal J :=
  CoverageIdeal.principal_inf localicRealCoverage I J

/-- Overlapping binary join relation in `LocalicRealFrame`: for `a < b < c < d` in `ℚ`,
`[(a, d)] = [(a, c)] ⊔ [(b, d)]`. -/
theorem localicRealInterval_eq_sup {a b c d : ℚ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    localicRealInterval a d (hab.trans (hbc.trans hcd)) =
      localicRealInterval a c (hab.trans hbc) ⊔ localicRealInterval b d (hbc.trans hcd) := by
  have hrel : localicRealCoverage.rel (.ioo a d (hab.trans (hbc.trans hcd)))
      {.ioo a c (hab.trans hbc), .ioo b d (hbc.trans hcd)} :=
    Or.inl ⟨a, b, c, d, hab, hbc, hcd, rfl, rfl⟩
  have h := CoverageIdeal.principal_eq_biSup_of_rel hrel
  simpa only [localicRealInterval_def, localicRealPrincipal_def, iSup_pair] using h

/-- Strict shrinking join relation in `LocalicRealFrame`: for `a < d` in `ℚ`,
`[(a, d)] = ⨆_{a < b < c < d} [(b, c)]`. -/
theorem localicRealInterval_eq_biSup {a d : ℚ} (had : a < d) :
    localicRealInterval a d had =
      ⨆ (b : ℚ) (c : ℚ) (hbc : b < c) (_ : a < b ∧ c < d), localicRealInterval b c hbc := by
  have hrel : localicRealCoverage.rel (.ioo a d had)
      {J : RatIntervalGen | ∃ (b c : ℚ) (hbc : b < c), a < b ∧ c < d ∧ J = .ioo b c hbc} :=
    Or.inr (Or.inl ⟨a, d, had, rfl, rfl⟩)
  refine le_antisymm ((CoverageIdeal.principal_le_biSup_of_rel hrel).trans (iSup₂_le ?_)) ?_
  · rintro _ ⟨b, c, hbc, hab, hcd, rfl⟩
    exact le_iSup₂_of_le b c (le_iSup₂_of_le hbc ⟨hab, hcd⟩ le_rfl)
  · exact iSup₂_le fun _ _ ↦ iSup₂_le fun hbc ⟨hab, hcd⟩ ↦
      localicRealPrincipal_mono ((RatIntervalGen.ioo_le_ioo_iff hbc had).mpr ⟨hab.le, hcd.le⟩)

/-! ### Frame homomorphisms between $\mathbb{R}_l$ and $L(\mathbb{R})$ -/

private theorem isCauchyCover_Iio_Ioi_real {b c : ℚ} (hbc : b < c) :
    IsCauchyCover ({Set.Iio (c : ℝ), Set.Ioi (b : ℝ)} : Set (Set ℝ)) := by
  have hbcR : (b : ℝ) < (c : ℝ) := Rat.cast_lt.mpr hbc
  let δ : ℝ := ((c : ℝ) - (b : ℝ)) / 2
  have hball : IsCauchyCover (Set.range fun x : ℝ ↦ Metric.ball x δ) :=
    subset_precoverClosure _ ⟨δ, by dsimp [δ]; linarith, Refines.refl _⟩
  refine hball.of_refines ?_
  rintro _ ⟨x, rfl⟩
  let mid : ℝ := ((b : ℝ) + (c : ℝ)) / 2
  rcases le_or_gt x mid with hx | hx
  · refine ⟨Set.Iio (c : ℝ), Or.inl rfl, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    change y < (c : ℝ); dsimp [δ, mid] at hy hx; linarith
  · refine ⟨Set.Ioi (b : ℝ), Or.inr rfl, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    change (b : ℝ) < y; dsimp [δ, mid] at hy hx; linarith

private theorem coverStronglyRatherBelow_rat_Ioo_real {a b c d : ℚ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    CoverStronglyRatherBelow (Set.Ioo (b : ℝ) (c : ℝ)) (Set.Ioo (a : ℝ) (d : ℝ)) := by
  rw [coverStronglyRatherBelow_iff]
  have habR : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hab
  have hbcR : (b : ℝ) < (c : ℝ) := Rat.cast_lt.mpr hbc
  have hcdR : (c : ℝ) < (d : ℝ) := Rat.cast_lt.mpr hcd
  let ε : ℝ := min ((b : ℝ) - (a : ℝ)) ((d : ℝ) - (c : ℝ)) / 2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr habR) (sub_pos.mpr hcdR))
  have hε₁ : 2 * ε ≤ (b : ℝ) - (a : ℝ) := by
    dsimp [ε]; linarith [min_le_left ((b : ℝ) - (a : ℝ)) ((d : ℝ) - (c : ℝ))]
  have hε₂ : 2 * ε ≤ (d : ℝ) - (c : ℝ) := by
    dsimp [ε]; linarith [min_le_right ((b : ℝ) - (a : ℝ)) ((d : ℝ) - (c : ℝ))]
  have hball : IsCauchyCover (Set.range fun x : ℝ ↦ Metric.ball x ε) :=
    subset_precoverClosure _ ⟨ε, hε, Refines.refl _⟩
  refine hball.of_refines ?_
  rintro _ ⟨x, rfl⟩
  rcases le_or_gt x ((b : ℝ) - ε) with hxb | hxb
  · refine ⟨(Set.Ioo (b : ℝ) (c : ℝ))ᶜ, Or.inl rfl, fun y hy hyIoo ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; linarith [hyIoo.1]
  · rcases le_or_gt ((c : ℝ) + ε) x with hxc | hxc
    · refine ⟨(Set.Ioo (b : ℝ) (c : ℝ))ᶜ, Or.inl rfl, fun y hy hyIoo ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; linarith [hyIoo.2]
    · refine ⟨Set.Ioo (a : ℝ) (d : ℝ), Or.inr rfl, fun y hy ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      exact ⟨by linarith, by linarith⟩

/-- Rational interval principals join to `⊤` in `PrecoverLocaleFrame ℝ`. -/
theorem iSup_ratIntervalGen_coverLocalePrincipal_eq_top :
    (⨆ I : RatIntervalGen, coverLocalePrincipal I.toRealSet) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← coverLocalePrincipal_univ,
    coverLocalePrincipal_eq_biSup_generatesCoverSpace generatesCoverSpace_ratIoo_real Set.univ]
  refine iSup₂_le ?_
  rintro _ ⟨⟨a, b, hab, rfl⟩, _⟩
  exact le_iSup (fun I : RatIntervalGen ↦ coverLocalePrincipal I.toRealSet) (.ioo a b hab)

/-- `coverLocalePrincipal ∘ RatIntervalGen.toRealSet` respects `localicRealCoverage.rel`. -/
theorem localicRealToCoverLocale_rel ⦃I : RatIntervalGen⦄ ⦃W : Set RatIntervalGen⦄
    (hrel : localicRealCoverage.rel I W) :
    coverLocalePrincipal I.toRealSet ≤ ⨆ J ∈ W, coverLocalePrincipal J.toRealSet := by
  rcases hrel with ⟨a, b, c, d, hab, hbc, hcd, rfl, rfl⟩ | ⟨a, d, had, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hcov := isCauchyCover_Iio_Ioi_real hbc
    have heq := coverLocalePrincipal_eq_biSup_inter_of_isCauchyCover hcov (Set.Ioo (a : ℝ) (d : ℝ))
    rw [iSup_pair] at heq ⊢
    simp only [RatIntervalGen.toRealSet_ioo]
    have h₁ : Set.Ioo (a : ℝ) (d : ℝ) ∩ Set.Iio (c : ℝ) = Set.Ioo (a : ℝ) (c : ℝ) := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      have hcdR : (c : ℝ) < (d : ℝ) := Rat.cast_lt.mpr hcd
      exact ⟨fun ⟨⟨hax, _⟩, hxc⟩ ↦ ⟨hax, hxc⟩, fun ⟨hax, hxc⟩ ↦ ⟨⟨hax, hxc.trans hcdR⟩, hxc⟩⟩
    have h₂ : Set.Ioo (a : ℝ) (d : ℝ) ∩ Set.Ioi (b : ℝ) = Set.Ioo (b : ℝ) (d : ℝ) := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      have habR : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hab
      exact ⟨fun ⟨⟨_, hxd⟩, hbx⟩ ↦ ⟨hbx, hxd⟩, fun ⟨hbx, hxd⟩ ↦ ⟨⟨habR.trans hbx, hxd⟩, hbx⟩⟩
    rw [h₁, h₂] at heq; exact heq.le
  · simp only [RatIntervalGen.toRealSet_ioo]
    rw [coverLocalePrincipal_eq_biSup_coverStronglyRatherBelow (Set.Ioo (a : ℝ) (d : ℝ))]
    refine iSup₂_le fun V hV ↦ ?_
    have hVcov : @IsCauchyCover ℝ (CoverSpace.ofUniformSpace ℝ).toPrecoverSpace
        {Vᶜ, Set.Ioo (a : ℝ) (d : ℝ)} := by
      rw [← CoverSpace.ofPseudoMetric_eq_ofUniformSpace]; exact coverStronglyRatherBelow_iff.mp hV
    obtain ⟨U₁, hU₁, hU₁nhds⟩ := UniformSpace.exists_mem_nhds_of_isCauchyCover hVcov (a : ℝ)
    have hVc_a : Vᶜ ∈ 𝓝 (a : ℝ) := by
      rcases hU₁ with rfl | hU₁Ioo
      · exact hU₁nhds
      · rw [mem_singleton_iff.mp hU₁Ioo] at hU₁nhds
        exact False.elim ((lt_irrefl (a : ℝ)) (mem_of_mem_nhds hU₁nhds).1)
    obtain ⟨U₂, hU₂, hU₂nhds⟩ := UniformSpace.exists_mem_nhds_of_isCauchyCover hVcov (d : ℝ)
    have hVc_d : Vᶜ ∈ 𝓝 (d : ℝ) := by
      rcases hU₂ with rfl | hU₂Ioo
      · exact hU₂nhds
      · rw [mem_singleton_iff.mp hU₂Ioo] at hU₂nhds
        exact False.elim ((lt_irrefl (d : ℝ)) (mem_of_mem_nhds hU₂nhds).2)
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.mp hVc_a
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.mp hVc_d
    have hadR : (a : ℝ) < (d : ℝ) := Rat.cast_lt.mpr had
    let δ : ℝ := min (min ε₁ ε₂) (((d : ℝ) - (a : ℝ)) / 3)
    have hδ : 0 < δ := lt_min (lt_min hε₁ hε₂) (by linarith)
    have hδ₁ : δ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ₂ : δ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ₃ : δ ≤ ((d : ℝ) - (a : ℝ)) / 3 := min_le_right _ _
    obtain ⟨b, habR, hbδ⟩ := exists_rat_btwn (show (a : ℝ) < (a : ℝ) + δ by linarith)
    obtain ⟨c, hcδ, hcdR⟩ := exists_rat_btwn (show (d : ℝ) - δ < (d : ℝ) by linarith)
    have hab : a < b := Rat.cast_lt.mp habR
    have hbc : b < c := Rat.cast_lt.mp (by linarith : (b : ℝ) < (c : ℝ))
    have hcd : c < d := Rat.cast_lt.mp hcdR
    have hVsub : V ⊆ Set.Ioo (b : ℝ) (c : ℝ) := fun x hxV ↦ by
      obtain ⟨hax, hxd⟩ := hV.subset hxV
      have hx₁ : ¬ x ∈ Metric.ball (a : ℝ) ε₁ := fun hx ↦ hball₁ hx hxV
      have hx₂ : ¬ x ∈ Metric.ball (d : ℝ) ε₂ := fun hx ↦ hball₂ hx hxV
      rw [Metric.mem_ball, Real.dist_eq, not_lt] at hx₁ hx₂
      rw [abs_of_pos (sub_pos.mpr hax)] at hx₁
      rw [abs_of_neg (sub_neg.mpr hxd)] at hx₂
      exact ⟨by linarith, by linarith⟩
    exact (coverLocalePrincipal_mono hVsub).trans
      (le_iSup₂_of_le (.ioo b c hbc) ⟨b, c, hbc, hab, hcd, rfl⟩ le_rfl)
  · simp only [RatIntervalGen.toRealSet_empty, coverLocalePrincipal_empty, bot_le]

/-- Frame homomorphism `FrameHom LocalicRealFrame (PrecoverLocaleFrame ℝ)` sending each rational
open interval `(a, b)` to `[Set.Ioo (a : ℝ) (b : ℝ)]`. -/
def localicRealToCoverLocaleFrameHom : FrameHom LocalicRealFrame (PrecoverLocaleFrame ℝ) :=
  CoverageIdeal.liftFrameHom (cov := localicRealCoverage)
    (fun I ↦ coverLocalePrincipal I.toRealSet)
    (fun I J ↦ by rw [RatIntervalGen.toRealSet_inf, coverLocalePrincipal_inter])
    iSup_ratIntervalGen_coverLocalePrincipal_eq_top localicRealToCoverLocale_rel

/-- Action of `localicRealToCoverLocaleFrameHom` on `localicRealPrincipal I`. -/
@[simp] theorem localicRealToCoverLocaleFrameHom_principal (I : RatIntervalGen) :
    localicRealToCoverLocaleFrameHom (localicRealPrincipal I) =
      coverLocalePrincipal I.toRealSet :=
  CoverageIdeal.liftFrameHom_principal (cov := localicRealCoverage) _ _ _ _ I

/-- Action of `localicRealToCoverLocaleFrameHom` on `localicRealInterval a b h`. -/
@[simp] theorem localicRealToCoverLocaleFrameHom_interval (a b : ℚ) (h : a < b) :
    localicRealToCoverLocaleFrameHom (localicRealInterval a b h) =
      coverLocalePrincipal (Set.Ioo (a : ℝ) (b : ℝ)) :=
  localicRealToCoverLocaleFrameHom_principal (.ioo a b h)

/-- Inductive subdivision of any rational interval `[(p, r)]` in `LocalicRealFrame` into rational
subintervals of width at most `η > 0`. -/
theorem localicRealInterval_le_biSup_small {p r η : ℚ} (hpr : p < r) (hη : 0 < η) :
    localicRealInterval p r hpr ≤
      ⨆ (u : ℚ) (v : ℚ) (huv : u < v) (_ : p ≤ u ∧ v ≤ r ∧ v - u ≤ η),
        localicRealInterval u v huv := by
  let step : ℚ := η / 2
  have hstep : 0 < step := half_pos hη
  have h2step : 2 * step = η := by dsimp [step]; ring
  suffices haux : ∀ (n : ℕ) (p₀ r₀ : ℚ) (h₀ : p₀ < r₀),
      r₀ - p₀ ≤ (n + 1 : ℚ) * step →
        localicRealInterval p₀ r₀ h₀ ≤
          ⨆ (u : ℚ) (v : ℚ) (huv : u < v) (_ : p₀ ≤ u ∧ v ≤ r₀ ∧ v - u ≤ η),
            localicRealInterval u v huv by
    obtain ⟨n, hn⟩ := exists_nat_ge ((r - p) / step)
    have h₁ : r - p ≤ (n : ℚ) * step := (div_le_iff₀ hstep).mp hn
    exact haux n p r hpr (by linarith)
  intro n; induction n with
  | zero =>
    intro p₀ r₀ h₀ hbound
    push_cast at hbound
    exact le_iSup₂_of_le p₀ r₀ (le_iSup₂_of_le h₀ ⟨le_rfl, le_rfl, by linarith⟩ le_rfl)
  | succ m ih =>
    intro p₀ r₀ h₀ hbound
    rcases le_or_gt (r₀ - p₀) η with hw | hw
    · exact le_iSup₂_of_le p₀ r₀ (le_iSup₂_of_le h₀ ⟨le_rfl, le_rfl, hw⟩ le_rfl)
    · let q₁ : ℚ := p₀ + step
      let q₂ : ℚ := p₀ + 2 * step
      have hpq₁ : p₀ < q₁ := by dsimp [q₁]; linarith
      have hq₁q₂ : q₁ < q₂ := by dsimp [q₁, q₂]; linarith
      have hq₂r : q₂ < r₀ := by dsimp [q₂]; linarith
      have hEq : localicRealInterval p₀ r₀ h₀ =
          localicRealInterval p₀ r₀ (hpq₁.trans (hq₁q₂.trans hq₂r)) := rfl
      rw [hEq, localicRealInterval_eq_sup hpq₁ hq₁q₂ hq₂r]
      refine sup_le ?_ ?_
      · exact le_iSup₂_of_le p₀ q₂
          (le_iSup₂_of_le (hpq₁.trans hq₁q₂) ⟨le_rfl, hq₂r.le, by dsimp [q₂]; linarith⟩ le_rfl)
      · have hbound' : r₀ - q₁ ≤ (m + 1 : ℚ) * step := by
          dsimp [q₁]; push_cast at hbound ⊢; linarith
        refine (ih q₁ r₀ (hq₁q₂.trans hq₂r) hbound').trans ?_
        exact iSup₂_le fun u v ↦ iSup₂_le fun huv ⟨hq₁u, hvr, hw'⟩ ↦
          le_iSup₂_of_le u v (le_iSup₂_of_le huv ⟨hpq₁.le.trans hq₁u, hvr, hw'⟩ le_rfl)

/-- Rational interval joins inside `U ∩ V` distribute as binary meets in `LocalicRealFrame`. -/
theorem coverLocaleToLocalicReal_inter (U V : Set ℝ) :
    (⨆ (I : RatIntervalGen) (_ : I.toRealSet ⊆ U ∩ V), localicRealPrincipal I) =
      (⨆ (I : RatIntervalGen) (_ : I.toRealSet ⊆ U), localicRealPrincipal I) ⊓
        (⨆ (I : RatIntervalGen) (_ : I.toRealSet ⊆ V), localicRealPrincipal I) := by
  refine le_antisymm (iSup₂_le fun I hI ↦ le_inf
    (le_iSup₂_of_le I (hI.trans inter_subset_left) le_rfl)
    (le_iSup₂_of_le I (hI.trans inter_subset_right) le_rfl)) ?_
  rw [iSup₂_inf_eq]; refine iSup₂_le fun I hIU ↦ ?_
  rw [inf_iSup₂_eq]; refine iSup₂_le fun J hJV ↦ ?_
  rw [← localicRealPrincipal_inf]
  exact le_iSup₂_of_le (I ⊓ J)
    (by rw [RatIntervalGen.toRealSet_inf]; exact inter_subset_inter hIU hJV) le_rfl

/-- Rational interval join inside `Set.univ` equals `⊤` in `LocalicRealFrame`. -/
theorem coverLocaleToLocalicReal_top :
    (⨆ (I : RatIntervalGen) (_ : I.toRealSet ⊆ (⊤ : Set ℝ)), localicRealPrincipal I) = ⊤ := by
  simp only [top_eq_univ, subset_univ, iSup_pos]
  exact (CoverageIdeal.top_eq_iSup_principal localicRealCoverage).symm

/-- Rational interval joins inside `U : Set ℝ` respect `(precoverMeetCoverage ℝ).rel`. -/
theorem coverLocaleToLocalicReal_rel ⦃U : Set ℝ⦄ ⦃W : Set (Set ℝ)⦄
    (hrel : (precoverMeetCoverage ℝ).rel U W) :
    (⨆ (I : RatIntervalGen) (_ : I.toRealSet ⊆ U), localicRealPrincipal I) ≤
      ⨆ B ∈ W, ⨆ (I : RatIntervalGen) (_ : I.toRealSet ⊆ B), localicRealPrincipal I := by
  rcases hrel with ⟨C, hC, rfl⟩ | rfl | ⟨rfl, rfl⟩
  · refine iSup₂_le fun I hIU ↦ ?_
    cases I with
    | empty => rw [localicRealPrincipal_empty]; exact bot_le
    | ioo a d had =>
      simp only [RatIntervalGen.toRealSet_ioo] at hIU
      rw [← localicRealInterval_def, localicRealInterval_eq_biSup had]
      refine iSup₂_le fun b c ↦ iSup₂_le fun hbc ⟨hab, hcd⟩ ↦ ?_
      have hC' : @IsCauchyCover ℝ (CoverSpace.ofUniformSpace ℝ).toPrecoverSpace C := by
        rwa [← CoverSpace.ofPseudoMetric_eq_ofUniformSpace]
      have hcov : Set.Icc (b : ℝ) (c : ℝ) ⊆ ⋃₀ (interior '' C) := fun x _ ↦ by
        obtain ⟨V, hVC, hVnhds⟩ := UniformSpace.exists_mem_nhds_of_isCauchyCover hC' x
        exact ⟨interior V, mem_image_of_mem _ hVC, mem_interior_iff_mem_nhds.mpr hVnhds⟩
      have hopen : ∀ t ∈ interior '' C, IsOpen t := by
        rintro _ ⟨_, _, rfl⟩; exact isOpen_interior
      obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_Icc hopen hcov
      obtain ⟨η, hη₀, hηδ⟩ := exists_rat_btwn hδ
      refine (localicRealInterval_le_biSup_small hbc (Rat.cast_pos.mp hη₀)).trans ?_
      refine iSup₂_le fun u v ↦ iSup₂_le fun huv ⟨hbu, hvc, hw⟩ ↦ ?_
      have hbuR : (b : ℝ) ≤ (u : ℝ) := Rat.cast_le.mpr hbu
      have hvcR : (v : ℝ) ≤ (c : ℝ) := Rat.cast_le.mpr hvc
      have huvR : (u : ℝ) < (v : ℝ) := Rat.cast_lt.mpr huv
      have hwR : (v : ℝ) - (u : ℝ) ≤ (η : ℝ) := by exact_mod_cast hw
      let mid : ℝ := ((u : ℝ) + (v : ℝ)) / 2
      have hmid : mid ∈ Set.Icc (b : ℝ) (c : ℝ) :=
        ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      obtain ⟨_, ⟨V, hVC, rfl⟩, hballV⟩ := hleb mid hmid
      have hsubUV : (RatIntervalGen.ioo u v huv).toRealSet ⊆ U ∩ V := fun x hx ↦ by
        simp only [RatIntervalGen.toRealSet_ioo, mem_Ioo] at hx
        have habR : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hab
        have hcdR : (c : ℝ) < (d : ℝ) := Rat.cast_lt.mpr hcd
        have hxball : x ∈ Metric.ball mid δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
        exact ⟨hIU ⟨by linarith, by linarith⟩, interior_subset (hballV hxball)⟩
      rw [localicRealInterval_def]
      exact le_iSup₂_of_le (U ∩ V) (mem_image_of_mem _ hVC)
        (le_iSup₂_of_le (.ioo u v huv) hsubUV le_rfl)
  · refine iSup₂_le fun I hIU ↦ ?_
    cases I with
    | empty => rw [localicRealPrincipal_empty]; exact bot_le
    | ioo a d had =>
      simp only [RatIntervalGen.toRealSet_ioo] at hIU
      rw [← localicRealInterval_def, localicRealInterval_eq_biSup had]
      refine iSup₂_le fun b c ↦ iSup₂_le fun hbc ⟨hab, hcd⟩ ↦ ?_
      have hrb : CoverStronglyRatherBelow (Set.Ioo (b : ℝ) (c : ℝ)) U :=
        (coverStronglyRatherBelow_rat_Ioo_real hab hbc hcd).mono_right hIU
      rw [localicRealInterval_def]
      exact le_iSup₂_of_le (Set.Ioo (b : ℝ) (c : ℝ)) hrb
        (le_iSup₂_of_le (.ioo b c hbc) Subset.rfl le_rfl)
  · refine iSup₂_le fun I hI ↦ ?_
    have hEq : I = .empty := RatIntervalGen.toRealSet_injective
      ((subset_empty_iff.mp hI).trans RatIntervalGen.toRealSet_empty.symm)
    rw [hEq, localicRealPrincipal_empty]; exact bot_le

/-- Inverse frame homomorphism `FrameHom (PrecoverLocaleFrame ℝ) LocalicRealFrame` sending `[U]` to
the join of `localicRealPrincipal I` over all formal rational intervals `I` with
`I.toRealSet ⊆ U`. -/
def coverLocaleToLocalicRealFrameHom : FrameHom (PrecoverLocaleFrame ℝ) LocalicRealFrame :=
  CoverageIdeal.liftFrameHomOfTop (cov := precoverMeetCoverage ℝ)
    (fun U ↦ ⨆ (I : RatIntervalGen) (_ : I.toRealSet ⊆ U), localicRealPrincipal I)
    coverLocaleToLocalicReal_inter coverLocaleToLocalicReal_top coverLocaleToLocalicReal_rel

/-- Action of `coverLocaleToLocalicRealFrameHom` on principal opens `[U]`. -/
@[simp] theorem coverLocaleToLocalicRealFrameHom_principal (U : Set ℝ) :
    coverLocaleToLocalicRealFrameHom (coverLocalePrincipal U) =
      ⨆ (I : RatIntervalGen) (_ : I.toRealSet ⊆ U), localicRealPrincipal I :=
  CoverageIdeal.liftFrameHomOfTop_principal (cov := precoverMeetCoverage ℝ) _ _ _ _ U

/-- Left-inverse identity
`coverLocaleToLocalicRealFrameHom ∘ localicRealToCoverLocaleFrameHom = id`. -/
@[simp] theorem coverLocaleToLocalicRealFrameHom_comp_localicRealToCoverLocaleFrameHom :
    coverLocaleToLocalicRealFrameHom.comp localicRealToCoverLocaleFrameHom =
      FrameHom.id LocalicRealFrame := by
  refine CoverageIdeal.frameHom_ext fun J ↦ ?_
  rw [← localicRealPrincipal_def]
  change coverLocaleToLocalicRealFrameHom
      (localicRealToCoverLocaleFrameHom (localicRealPrincipal J)) = localicRealPrincipal J
  rw [localicRealToCoverLocaleFrameHom_principal, coverLocaleToLocalicRealFrameHom_principal]
  exact le_antisymm (iSup₂_le fun _ hIJ ↦ localicRealPrincipal_mono hIJ)
    (le_iSup₂_of_le J Subset.rfl le_rfl)

/-- Right-inverse identity
`localicRealToCoverLocaleFrameHom ∘ coverLocaleToLocalicRealFrameHom = id`. -/
@[simp] theorem localicRealToCoverLocaleFrameHom_comp_coverLocaleToLocalicRealFrameHom :
    localicRealToCoverLocaleFrameHom.comp coverLocaleToLocalicRealFrameHom =
      FrameHom.id (PrecoverLocaleFrame ℝ) := by
  refine CoverageIdeal.frameHom_ext fun U ↦ ?_
  rw [← coverLocalePrincipal_def]
  change localicRealToCoverLocaleFrameHom
      (coverLocaleToLocalicRealFrameHom (coverLocalePrincipal U)) = coverLocalePrincipal U
  rw [coverLocaleToLocalicRealFrameHom_principal, map_iSup₂]
  simp only [localicRealToCoverLocaleFrameHom_principal]
  refine le_antisymm (iSup₂_le fun _ hIU ↦ coverLocalePrincipal_mono hIU) ?_
  conv_lhs =>
    rw [coverLocalePrincipal_eq_biSup_generatesCoverSpace generatesCoverSpace_ratIoo_real U]
  refine iSup₂_le ?_
  rintro _ ⟨⟨a, b, hab, rfl⟩, hsub⟩
  exact le_iSup₂_of_le (.ioo a b hab) hsub le_rfl

/-- Order isomorphism `LocalicRealFrame ≃o PrecoverLocaleFrame ℝ` between the frame of opens of
$\mathbb{R}_l$ and the frame of opens of $L(\mathbb{R})$. -/
def localicRealFrameOrderIso : LocalicRealFrame ≃o PrecoverLocaleFrame ℝ where
  toFun := localicRealToCoverLocaleFrameHom
  invFun := coverLocaleToLocalicRealFrameHom
  left_inv I :=
    DFunLike.congr_fun coverLocaleToLocalicRealFrameHom_comp_localicRealToCoverLocaleFrameHom I
  right_inv I :=
    DFunLike.congr_fun localicRealToCoverLocaleFrameHom_comp_coverLocaleToLocalicRealFrameHom I
  map_rel_iff' {I J} :=
    ⟨fun h ↦ by
      have h' : coverLocaleToLocalicRealFrameHom (localicRealToCoverLocaleFrameHom I) ≤
          coverLocaleToLocalicRealFrameHom (localicRealToCoverLocaleFrameHom J) :=
        OrderHomClass.mono coverLocaleToLocalicRealFrameHom h
      have hI : coverLocaleToLocalicRealFrameHom (localicRealToCoverLocaleFrameHom I) = I :=
        DFunLike.congr_fun coverLocaleToLocalicRealFrameHom_comp_localicRealToCoverLocaleFrameHom I
      have hJ : coverLocaleToLocalicRealFrameHom (localicRealToCoverLocaleFrameHom J) = J :=
        DFunLike.congr_fun coverLocaleToLocalicRealFrameHom_comp_localicRealToCoverLocaleFrameHom J
      rwa [hI, hJ] at h',
    fun h ↦ OrderHomClass.mono localicRealToCoverLocaleFrameHom h⟩

/-- The frame of opens of the localic reals $\mathbb{R}_l$ is a regular frame. -/
instance instIsRegularFrameLocalicRealFrame : Order.IsRegularFrame LocalicRealFrame where
  eq_sSup_ratherBelow I := by
    refine le_antisymm ?_ (sSup_le fun _ hx ↦ hx.le)
    have hI : coverLocaleToLocalicRealFrameHom (localicRealToCoverLocaleFrameHom I) = I :=
      DFunLike.congr_fun coverLocaleToLocalicRealFrameHom_comp_localicRealToCoverLocaleFrameHom I
    conv_lhs =>
      rw [← hI, Order.IsRegularFrame.eq_sSup_ratherBelow (localicRealToCoverLocaleFrameHom I)]
    rw [map_sSup]
    refine sSup_le ?_
    rintro _ ⟨y, hy, rfl⟩
    refine le_sSup ?_
    simp only [mem_ofPred_eq, Order.ratherBelow_iff_exists] at hy ⊢
    obtain ⟨c, hbot, htop⟩ := hy
    refine ⟨coverLocaleToLocalicRealFrameHom c, ?_, ?_⟩
    · rw [← map_inf, hbot, map_bot]
    · rw [← hI, ← map_sup, htop, map_top]

/-- The locale $\mathbb{R}_l$ of real numbers is regular. -/
instance instIsRegularFrameLocalicRealLocale : Order.IsRegularFrame LocalicRealLocale :=
  instIsRegularFrameLocalicRealFrame

/-- Canonical isomorphism $\mathbb{R}_l \cong L(\mathbb{R})$ in the category `Locale`. -/
def localicRealLocaleIso : LocalicRealLocale ≅ CoverLocale ℝ where
  hom := (Frm.ofHom coverLocaleToLocalicRealFrameHom).op
  inv := (Frm.ofHom localicRealToCoverLocaleFrameHom).op
  hom_inv_id := by
    change (Frm.ofHom coverLocaleToLocalicRealFrameHom).op ≫
      (Frm.ofHom localicRealToCoverLocaleFrameHom).op = 𝟙 (op (Frm.of LocalicRealFrame))
    rw [← op_comp, ← Frm.ofHom_comp,
      coverLocaleToLocalicRealFrameHom_comp_localicRealToCoverLocaleFrameHom, Frm.ofHom_id, op_id]
  inv_hom_id := by
    change (Frm.ofHom localicRealToCoverLocaleFrameHom).op ≫
      (Frm.ofHom coverLocaleToLocalicRealFrameHom).op = 𝟙 (op (Frm.of (PrecoverLocaleFrame ℝ)))
    rw [← op_comp, ← Frm.ofHom_comp,
      localicRealToCoverLocaleFrameHom_comp_coverLocaleToLocalicRealFrameHom, Frm.ofHom_id, op_id]

/-- Forward morphism underlying `localicRealLocaleIso`. -/
@[simp] theorem localicRealLocaleIso_hom :
    localicRealLocaleIso.hom = (Frm.ofHom coverLocaleToLocalicRealFrameHom).op := rfl

/-- Inverse morphism underlying `localicRealLocaleIso`. -/
@[simp] theorem localicRealLocaleIso_inv :
    localicRealLocaleIso.inv = (Frm.ofHom localicRealToCoverLocaleFrameHom).op := rfl

end Papers.arxiv_2412_20835
