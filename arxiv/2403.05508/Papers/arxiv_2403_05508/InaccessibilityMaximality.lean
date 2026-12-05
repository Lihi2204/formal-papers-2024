module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mbekezeli Nxumalo, "On maximal nowhere
   dense sublocales", arXiv:2403.05508, https://arxiv.org/abs/2403.05508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.CompactlyGenerated.Basic
public import Papers.arxiv_2403_05508.HomogeneousMaximalNowhereDense
public import Papers.arxiv_2403_05508.InaccessibleSublocales
import Mathlib.Order.Zorn

/-!
# Inaccessibility, Maximal Nowhere Density, and Global Frame Equivalences

Relationships between almost inaccessible and inaccessible sublocales, maximal nowhere density,
and homogeneous maximal nowhere density, compact-frame relative-interior witnesses, clopen
heredity, crowded Hausdorff one-point sublocales, regular-closedness inside complemented nowhere
dense sublocales, the six-way global frame characterization, and finite-chain witnesses under
standard Lean axioms for Mbekezeli Nxumalo, *On maximal nowhere dense sublocales*
(`arXiv:2403.05508v1`).

## Main declarations

- `Papers.«arxiv-2403.05508».IsAlmostInaccessibleSublocale.isMaximalNowhereDense_of_self`,
  `Papers.«arxiv-2403.05508».IsMaximalNowhereDense.exists_mem_notMem_interiorIn_closure_inf`,
  `Papers.«arxiv-2403.05508».IsMaximalNowhereDense.exists_mem_notMem_interiorIn_inf_closure`,
  `Papers.«arxiv-2403.05508».isAlmostInaccessibleSublocale_of_le_hmnd`,
  `Papers.«arxiv-2403.05508».maximal_and_almostInaccessible_of_isClosed_isNowhereDense`:
  self-almost-inaccessibility implies maximal nowhere density, compact-frame element witness, and
  almost `F`-inaccessibility of all sublocales of a homogeneous maximal nowhere dense `F`.
- `Papers.«arxiv-2403.05508».IsOpenSublocaleIn.trans`,
  `Papers.«arxiv-2403.05508».IsClosedSublocaleIn.trans`,
  `Papers.«arxiv-2403.05508».IsClopenSublocaleIn.trans`,
  `Papers.«arxiv-2403.05508».isAlmostInaccessibleSublocale_self_of_isClopenSublocaleIn`:
  transitivity of relative openness/closedness/clopenness and self-almost-inaccessibility of
  `F`-clopen sublocales.
- `Papers.«arxiv-2403.05508».existsUnique_spacePointElement_eq_of_infPrime`,
  `Papers.«arxiv-2403.05508».isClosed_and_isNowhereDense_codenseSublocale_of_t2Space`,
  `Papers.«arxiv-2403.05508».isMaximalNowhereDense_codenseSublocale_of_t2Space`,
  `Papers.«arxiv-2403.05508».isHomogeneousMaximalNowhereDense_codenseSublocale_of_t2Space`,
  `Papers.«arxiv-2403.05508».exists_crowded_t2Space_almostInaccessible_codenseSublocale`:
  one-point sublocales of crowded Hausdorff spaces, Euclidean `ℝ` verification, and Hewitt's
  maximal crowded refinement of `ℝ`.
- `Papers.«arxiv-2403.05508».isRegularClosedIn_of_isComplementedSublocale`:
  every homogeneous maximal nowhere dense sublocale is regular-closed in any complemented nowhere
  dense sublocale containing it.
- `Papers.«arxiv-2403.05508».forall_isMaximalNowhereDense_tfae`,
  `Papers.«arxiv-2403.05508».isClosed_and_isNowhereDense_ne_bot_fin_three_iff`,
  `Papers.«arxiv-2403.05508».forall_isNowhereDense_isMaximalNowhereDense_fin_three`:
  six-way characterization of frames in which every non-void nowhere dense sublocale is maximal
  nowhere dense, and its `Fin 3` witness.

## Source correspondence

- Section 4 (`\label{inaccessandmnd}`, lines 678–855) of `main.tex`
  (`arXiv:2403.05508v1`): Theorem 4.14 (`\label{maximal}`), Proposition 4.15
  (`\label{hmndclopen}`), Example 4.16 (`\label{exmnd}`), Proposition 4.17 (lines 787–812),
  Theorem 4.18 (`\label{thmmnd}`), and Example 4.19 (lines 852–854).
-/

public section

namespace Papers.arxiv_2403_05508

/-! ### Almost inaccessibility, compact element witnesses, and sublocale heredity -/

section MaximalAndInaccessibility

variable {L : Type*} [Order.Frame L]

private lemma closedSublocale_le_openSublocale_iff {b u : L} :
    Sublocale.closedSublocale b ≤ Sublocale.openSublocale u ↔ b ⊔ u = ⊤ := by
  rw [(isComplementedSublocale_openSublocale u).le_iff_inf_hnot_eq_bot, supplement_openSublocale,
    ← closedSublocale_sup, closedSublocale_eq_bot_iff]

private lemma openSublocale_sup (x y : L) :
    Sublocale.openSublocale (x ⊔ y) = Sublocale.openSublocale x ⊔ Sublocale.openSublocale y := by
  have h := Sublocale.openSublocale_sSup ({x, y} : Set L)
  rwa [sSup_pair, Set.image_pair, sSup_pair] at h

private lemma openSublocale_finsetSup {ι : Type*} (B : Finset ι) (f : ι → L) :
    Sublocale.openSublocale (B.sup f) = B.sup (fun z ↦ Sublocale.openSublocale (f z)) := by
  classical
  induction B using Finset.induction_on with
  | empty => exact openSublocale_bot
  | insert z s _ ih => simp only [Finset.sup_insert, openSublocale_sup, ih]

private lemma closure_finsetSup {ι : Type*} (B : Finset ι) (f : ι → Sublocale L) :
    (B.sup f).closure = B.sup (fun z ↦ (f z).closure) := by
  classical
  induction B using Finset.induction_on with
  | empty => exact isClosedSublocale_iff_closure_eq.mp isClosedSublocale_bot
  | insert z s _ ih => simp only [Finset.sup_insert, closure_sup, ih]

private lemma IsLinearSublocale.inf_sup {S T₁ T₂ : Sublocale L} (hS : IsLinearSublocale S) :
    S ⊓ (T₁ ⊔ T₂) = S ⊓ T₁ ⊔ S ⊓ T₂ := by
  rw [← sSup_pair, isLinearSublocale_iff.mp hS, iSup_pair]

private lemma IsLinearSublocale.inf_finsetSup {ι : Type*} {S : Sublocale L}
    (hS : IsLinearSublocale S) (B : Finset ι) (g : ι → Sublocale L) :
    S ⊓ B.sup g = B.sup (fun z ↦ S ⊓ g z) := by
  classical
  induction B using Finset.induction_on with
  | empty => exact inf_bot_eq S
  | insert z s _ ih => simp only [Finset.sup_insert, hS.inf_sup, ih]

/-- Any non-void nowhere dense sublocale `F` that is almost `F`-inaccessible in `L` is maximal
nowhere dense in `L`. -/
theorem IsAlmostInaccessibleSublocale.isMaximalNowhereDense_of_self {F : Sublocale L}
    (hF_ne : F ≠ ⊥) (hF_nd : IsNowhereDenseSublocale F)
    (hF_ainac : IsAlmostInaccessibleSublocale F F) :
    IsMaximalNowhereDense F := by
  refine isMaximalNowhereDense_of_forall_nowhereDenseIn_sdiff hF_nd fun N hN hbot ↦ hF_ne ?_
  have heq := isAlmostInaccessibleSublocale_self_iff_forall_eq_closureIn.mp hF_ainac N hN
  rw [hbot, closureIn_def, isClosedSublocale_iff_closure_eq.mp isClosedSublocale_bot,
    inf_bot_eq] at heq
  exact heq

/-- Closed-sublocale specialization: if `b ≠ ⊤` is dense in `L` and `Sublocale.closedSublocale b`
is almost `(Sublocale.closedSublocale b)`-inaccessible, then `Sublocale.closedSublocale b` is
maximal nowhere dense in `L`. -/
theorem isMaximalNowhereDense_closedSublocale_of_isAlmostInaccessibleSublocale_self {b : L}
    (hb_ne : b ≠ ⊤) (hb_dense : IsDenseElement b)
    (h_ainac : IsAlmostInaccessibleSublocale
      (Sublocale.closedSublocale b) (Sublocale.closedSublocale b)) :
    IsMaximalNowhereDense (Sublocale.closedSublocale b) :=
  h_ainac.isMaximalNowhereDense_of_self (closedSublocale_ne_bot_iff.mpr hb_ne)
    (isNowhereDenseSublocale_closedSublocale_iff.mpr hb_dense)

/-- In a compact frame (`IsCompactElement (⊤ : L)`), every closed maximal nowhere dense sublocale
`F` contains an element `x ∈ F` that avoids `interiorIn F (N.closure ⊓ F)` for every
`(⊤ \ F)`-nowhere dense sublocale `N`. -/
theorem IsMaximalNowhereDense.exists_mem_notMem_interiorIn_closure_inf
    (hL : IsCompactElement (⊤ : L)) {F : Sublocale L} (hF_cl : IsClosedSublocale F)
    (hF_mnd : IsMaximalNowhereDense F) :
    ∃ x ∈ F, ∀ N : Sublocale L, IsNowhereDenseIn N ((⊤ : Sublocale L) \ F) →
      x ∉ interiorIn F (N.closure ⊓ F) := by
  classical
  obtain ⟨b, rfl⟩ := isClosedSublocale_iff.mp hF_cl
  set F : Sublocale L := Sublocale.closedSublocale b
  by_contra! hall
  have hex : ∀ z : F, ∃ N : Sublocale L,
      IsNowhereDenseIn N ((⊤ : Sublocale L) \ F) ∧ z.1 ∈ interiorIn F (N.closure ⊓ F) :=
    fun z ↦ hall z.1 z.2
  choose N hN_nd hz_mem using hex
  have hopen : ∀ z : F, ∃ a : L,
      interiorIn F ((N z).closure ⊓ F) = F ⊓ Sublocale.openSublocale a :=
    fun z ↦ isOpenSublocaleIn_iff.mp (isOpenSublocaleIn_interiorIn F ((N z).closure ⊓ F))
  choose a ha_eq using hopen
  have hF_le_open : F ≤ Sublocale.openSublocale (⨆ z : F, a z) := by
    intro y hy
    let z : F := ⟨y, hy⟩
    have hy_in : y ∈ F ⊓ Sublocale.openSublocale (a z) := ha_eq z ▸ hz_mem z
    have hsub : Sublocale.openSublocale (a z) ≤ Sublocale.openSublocale (⨆ w : F, a w) :=
      Sublocale.openSublocale_le_openSublocale_iff.mpr (le_iSup a z)
    exact hsub (Sublocale.mem_inf.mp hy_in).2
  have hcov : b ⊔ ⨆ z : F, a z = ⊤ := closedSublocale_le_openSublocale_iff.mp hF_le_open
  let f : Option F → L := fun o ↦ Option.elim o b a
  have htop_le : (⊤ : L) ≤ ⨆ o : Option F, f o := by
    have hiSup : (⨆ o : Option F, f o) = b ⊔ ⨆ z : F, a z := by
      refine le_antisymm (iSup_le fun o ↦ ?_)
        (sup_le (le_iSup f none) (iSup_le fun z ↦ le_iSup f (some z)))
      cases o with
      | none => exact le_sup_left
      | some z => exact (le_iSup a z).trans le_sup_right
    exact hcov.symm.trans_le hiSup.symm.le
  obtain ⟨s, hs⟩ := hL.exists_finset_of_le_iSup f htop_le
  let B : Finset F := s.biUnion (fun o ↦ Option.elim o ∅ singleton)
  have hcov_fin : b ⊔ B.sup a = ⊤ := by
    refine top_unique (hs.trans (iSup₂_le fun o ho ↦ ?_))
    cases o with
    | none => exact le_sup_left
    | some z =>
      have hzB : z ∈ B := Finset.mem_biUnion.mpr ⟨some z, ho, Finset.mem_singleton_self z⟩
      exact (Finset.le_sup hzB).trans le_sup_right
  have hF_le_B : F ≤ Sublocale.openSublocale (B.sup a) :=
    closedSublocale_le_openSublocale_iff.mpr hcov_fin
  have hF_lin : IsLinearSublocale F :=
    (isComplementedSublocale_closedSublocale b).isLinearSublocale
  set A : Sublocale L := (B.sup N).closure
  have hF_le_A : F ≤ A := by
    calc F
      _ ≤ F ⊓ Sublocale.openSublocale (B.sup a) := le_inf le_rfl hF_le_B
      _ = F ⊓ B.sup (fun z ↦ Sublocale.openSublocale (a z)) := by rw [openSublocale_finsetSup]
      _ = B.sup (fun z ↦ F ⊓ Sublocale.openSublocale (a z)) := hF_lin.inf_finsetSup B _
      _ ≤ B.sup (fun z ↦ (N z).closure) := Finset.sup_mono_fun fun z _ ↦ by
        rw [← ha_eq z]; exact (interiorIn_le F ((N z).closure ⊓ F)).trans inf_le_left
      _ = A := (closure_finsetSup B N).symm
  have hA_nd : IsNowhereDenseSublocale A :=
    isNowhereDenseSublocale_closure_iff.mpr
      (IsNowhereDenseSublocale.finsetSup fun z _ ↦ (hN_nd z).isNowhereDenseSublocale)
  have hFA_nd : IsNowhereDenseIn F A := by
    rw [isNowhereDenseIn_iff_le_closure_inf_hnot_closure]
    refine ⟨hF_le_A, ?_⟩
    have hBN_le : B.sup N ≤ A ⊓ ￢F.closure := by
      refine le_inf (Sublocale.le_closure _) ?_
      rw [Sublocale.closure_closedSublocale b, ← top_sdiff']
      exact Finset.sup_le fun z _ ↦ (hN_nd z).le
    exact Sublocale.closure_mono hBN_le
  exact (isMaximalNowhereDense_iff.mp hF_mnd).2 ⟨A, hA_nd, hFA_nd⟩

/-- Symmetric `F ⊓ N.closure` formulation of
`IsMaximalNowhereDense.exists_mem_notMem_interiorIn_closure_inf`. -/
theorem IsMaximalNowhereDense.exists_mem_notMem_interiorIn_inf_closure
    (hL : IsCompactElement (⊤ : L)) {F : Sublocale L} (hF_cl : IsClosedSublocale F)
    (hF_mnd : IsMaximalNowhereDense F) :
    ∃ x ∈ F, ∀ N : Sublocale L, IsNowhereDenseIn N ((⊤ : Sublocale L) \ F) →
      x ∉ interiorIn F (F ⊓ N.closure) := by
  obtain ⟨x, hxF, hx⟩ := hF_mnd.exists_mem_notMem_interiorIn_closure_inf hL hF_cl
  exact ⟨x, hxF, fun N hN ↦ inf_comm N.closure F ▸ hx N hN⟩

/-- Every sublocale `B` contained in a homogeneous maximal nowhere dense sublocale `F` is almost
`F`-inaccessible. -/
theorem isAlmostInaccessibleSublocale_of_le_hmnd
    {F B : Sublocale L} (hF : IsHomogeneousMaximalNowhereDense F) (hBF : B ≤ F) :
    IsAlmostInaccessibleSublocale B F := by
  rw [isAlmostInaccessibleSublocale_iff_inf_interiorIn_eq_bot
    hF.isClosedSublocale.isComplementedSublocale hBF]
  intro N hN
  set U : Sublocale L := interiorIn F (F ⊓ N.closure)
  by_contra hne
  have hU_ne : U ≠ ⊥ := fun hbot ↦ hne (by rw [hbot, inf_bot_eq])
  have hU_le_F : U ≤ F := interiorIn_le_left F (F ⊓ N.closure)
  have hU_le_Ncl : U ≤ N.closure := (interiorIn_le F (F ⊓ N.closure)).trans inf_le_right
  have hclIn : closureIn F U = U.closure :=
    closureIn_eq_closure_of_isClosedSublocale hF.isClosedSublocale hU_le_F
  have hrc : IsRegularClosedIn U.closure F :=
    isRegularClosedIn_iff.mpr ⟨U, isOpenSublocaleIn_interiorIn F (F ⊓ N.closure), hclIn.symm⟩
  have hUcl_ne : U.closure ≠ ⊥ := fun hbot ↦ hU_ne (le_bot_iff.mp (U.le_closure.trans_eq hbot))
  have hUcl_mnd : IsMaximalNowhereDense U.closure :=
    (isHomogeneousMaximalNowhereDense_iff.mp hF).2.2 U.closure hrc hUcl_ne
  have hNcl_nd : IsNowhereDenseSublocale N.closure :=
    isNowhereDenseSublocale_closure_iff.mpr hN.isNowhereDenseSublocale
  have hUcl_in_Ncl : IsNowhereDenseIn U.closure N.closure := by
    rw [isNowhereDenseIn_iff_le_closure_inf_hnot_closure]
    refine ⟨(Sublocale.closure_mono hU_le_Ncl).trans_eq N.closure_idem, ?_⟩
    have hUcl_le_F : U.closure ≤ F := by rw [← hclIn, closureIn_def]; exact inf_le_left
    have hN_le : N ≤ N.closure ⊓ ￢U.closure.closure := by
      rw [U.closure_idem]
      exact le_inf N.le_closure ((top_sdiff' F ▸ hN.le).trans (hnot_anti hUcl_le_F))
    exact Sublocale.closure_mono hN_le
  exact (isMaximalNowhereDense_iff.mp hUcl_mnd).2 ⟨N.closure, hNcl_nd, hUcl_in_Ncl⟩

/-- Every homogeneous maximal nowhere dense sublocale `F` is almost `F`-inaccessible. -/
theorem IsHomogeneousMaximalNowhereDense.isAlmostInaccessibleSublocale_self {F : Sublocale L}
    (hF : IsHomogeneousMaximalNowhereDense F) :
    IsAlmostInaccessibleSublocale F F :=
  isAlmostInaccessibleSublocale_of_le_hmnd hF le_rfl

/-- Combined three-part relationship for a non-void closed nowhere dense sublocale `F` of a frame
`L`: self-almost-inaccessibility yields maximal nowhere density, compactness of `L` yields an
element of `F` avoiding every `interiorIn F (N.closure ⊓ F)` for `(⊤ \ F)`-nowhere dense `N`, and
homogeneous maximal nowhere density yields almost `F`-inaccessibility of all sublocales of `F`. -/
theorem maximal_and_almostInaccessible_of_isClosed_isNowhereDense {F : Sublocale L}
    (hF_ne : F ≠ ⊥) (hF_cl : IsClosedSublocale F) (hF_nd : IsNowhereDenseSublocale F) :
    (IsAlmostInaccessibleSublocale F F → IsMaximalNowhereDense F) ∧
      (IsCompactElement (⊤ : L) → IsMaximalNowhereDense F →
        ∃ x ∈ F, ∀ N : Sublocale L, IsNowhereDenseIn N ((⊤ : Sublocale L) \ F) →
          x ∉ interiorIn F (N.closure ⊓ F)) ∧
      (IsHomogeneousMaximalNowhereDense F →
        ∀ B : Sublocale L, B ≤ F → IsAlmostInaccessibleSublocale B F) :=
  ⟨fun h ↦ h.isMaximalNowhereDense_of_self hF_ne hF_nd,
    fun hL hmnd ↦ hmnd.exists_mem_notMem_interiorIn_closure_inf hL hF_cl,
    fun hhmnd _ hBF ↦ isAlmostInaccessibleSublocale_of_le_hmnd hhmnd hBF⟩

end MaximalAndInaccessibility

/-! ### Clopen sublocales of homogeneous maximal nowhere dense sublocales -/

section ClopenAlmostInaccessible

variable {L : Type*} [Order.Frame L]

/-- Transitivity of relative openness: if `W` is `A`-open and `A` is `F`-open, then `W` is
`F`-open. -/
theorem IsOpenSublocaleIn.trans {W A F : Sublocale L} (hWA : IsOpenSublocaleIn W A)
    (hAF : IsOpenSublocaleIn A F) : IsOpenSublocaleIn W F := by
  obtain ⟨w, rfl⟩ := isOpenSublocaleIn_iff.mp hWA
  obtain ⟨a, rfl⟩ := isOpenSublocaleIn_iff.mp hAF
  exact isOpenSublocaleIn_iff.mpr ⟨a ⊓ w, by rw [Sublocale.openSublocale_inf, inf_assoc]⟩

/-- Transitivity of relative closedness: if `W` is `A`-closed and `A` is `F`-closed, then `W` is
`F`-closed. -/
theorem IsClosedSublocaleIn.trans {W A F : Sublocale L} (hWA : IsClosedSublocaleIn W A)
    (hAF : IsClosedSublocaleIn A F) : IsClosedSublocaleIn W F := by
  obtain ⟨w, rfl⟩ := isClosedSublocaleIn_iff.mp hWA
  obtain ⟨a, rfl⟩ := isClosedSublocaleIn_iff.mp hAF
  exact isClosedSublocaleIn_iff.mpr ⟨a ⊔ w, by rw [closedSublocale_sup, inf_assoc]⟩

/-- Transitivity of relative clopenness: if `W` is `A`-clopen and `A` is `F`-clopen, then `W` is
`F`-clopen. -/
theorem IsClopenSublocaleIn.trans {W A F : Sublocale L} (hWA : IsClopenSublocaleIn W A)
    (hAF : IsClopenSublocaleIn A F) : IsClopenSublocaleIn W F := by
  obtain ⟨hWAc, hWAo⟩ := isClopenSublocaleIn_iff.mp hWA
  obtain ⟨hAFc, hAFo⟩ := isClopenSublocaleIn_iff.mp hAF
  exact isClopenSublocaleIn_iff.mpr ⟨hWAc.trans hAFc, hWAo.trans hAFo⟩

/-- Every `F`-clopen sublocale `A` of a homogeneous maximal nowhere dense sublocale `F` is almost
`A`-inaccessible as a sublocale of `L`. -/
theorem isAlmostInaccessibleSublocale_self_of_isClopenSublocaleIn
    {F A : Sublocale L} (hF : IsHomogeneousMaximalNowhereDense F)
    (hAF : IsClopenSublocaleIn A F) :
    IsAlmostInaccessibleSublocale A A := by
  obtain ⟨hAFc, hAFo⟩ := isClopenSublocaleIn_iff.mp hAF
  have hA_cl : IsClosedSublocale A := hAFc.isClosedSublocale hF.isClosedSublocale
  rw [isAlmostInaccessibleSublocale_iff_inf_interiorIn_eq_bot
    hA_cl.isComplementedSublocale le_rfl]
  intro N hN
  set W : Sublocale L := interiorIn A (A ⊓ N.closure)
  by_contra hne
  have hW_ne : W ≠ ⊥ := fun hbot ↦ hne (by rw [hbot, inf_bot_eq])
  have hW_openF : IsOpenSublocaleIn W F :=
    (isOpenSublocaleIn_interiorIn A (A ⊓ N.closure)).trans hAFo
  have hW_le_A : W ≤ A := interiorIn_le_left A (A ⊓ N.closure)
  have hW_le_Ncl : W ≤ N.closure := (interiorIn_le A (A ⊓ N.closure)).trans inf_le_right
  have hclIn : closureIn F W = W.closure :=
    closureIn_eq_closure_of_isClosedSublocale hF.isClosedSublocale (hW_le_A.trans hAFc.le)
  have hrc : IsRegularClosedIn W.closure F :=
    isRegularClosedIn_iff.mpr ⟨W, hW_openF, hclIn.symm⟩
  have hWcl_ne : W.closure ≠ ⊥ := fun hbot ↦ hW_ne (le_bot_iff.mp (W.le_closure.trans_eq hbot))
  have hWcl_mnd : IsMaximalNowhereDense W.closure :=
    (isHomogeneousMaximalNowhereDense_iff.mp hF).2.2 W.closure hrc hWcl_ne
  have hNcl_nd : IsNowhereDenseSublocale N.closure :=
    isNowhereDenseSublocale_closure_iff.mpr hN.isNowhereDenseSublocale
  have hWcl_le_A : W.closure ≤ A :=
    (Sublocale.closure_mono hW_le_A).trans_eq (isClosedSublocale_iff_closure_eq.mp hA_cl)
  have hWcl_in_Ncl : IsNowhereDenseIn W.closure N.closure := by
    rw [isNowhereDenseIn_iff_le_closure_inf_hnot_closure]
    refine ⟨(Sublocale.closure_mono hW_le_Ncl).trans_eq N.closure_idem, ?_⟩
    have hN_le : N ≤ N.closure ⊓ ￢W.closure.closure := by
      rw [W.closure_idem]
      exact le_inf N.le_closure ((top_sdiff' A ▸ hN.le).trans (hnot_anti hWcl_le_A))
    exact Sublocale.closure_mono hN_le
  exact (isMaximalNowhereDense_iff.mp hWcl_mnd).2 ⟨N.closure, hNcl_nd, hWcl_in_Ncl⟩

end ClopenAlmostInaccessible

/-! ### One-point sublocales of crowded Hausdorff spaces -/

section HausdorffOnePointSublocales

/-- On a sober (`T₀` and quasi-sober) topological space `X`, every meet-prime open set
`p : TopologicalSpace.Opens X` is of the form `spacePointElement x` for a unique `x : X`. -/
theorem existsUnique_spacePointElement_eq_of_infPrime {X : Type*} [TopologicalSpace X]
    [T0Space X] [QuasiSober X] {p : TopologicalSpace.Opens X} (hp : InfPrime p) :
    ∃! x : X, spacePointElement x = p := by
  let ξ : Locale.PT (TopologicalSpace.Opens X) := Locale.PT.ofInfPrime hp
  refine ⟨(Locale.homeomorphPTOpens X).symm ξ, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [spacePointElement_eq_primeElement, ← Locale.homeomorphPTOpens_apply,
      (Locale.homeomorphPTOpens X).apply_symm_apply, Locale.PT.primeElement_ofInfPrime]
  · dsimp only at hy
    apply (Locale.homeomorphPTOpens X).injective
    rw [(Locale.homeomorphPTOpens X).apply_symm_apply]
    have hprime : (Locale.homeomorphPTOpens X y).primeElement = p := by
      rw [Locale.homeomorphPTOpens_apply, ← spacePointElement_eq_primeElement, hy]
    rw [← Locale.PT.ofInfPrime_primeElement (Locale.homeomorphPTOpens X y)]
    exact FrameHom.ext fun U ↦ propext <| by
      rw [Locale.PT.ofInfPrime_apply, Locale.PT.ofInfPrime_apply, hprime]

/-- On a `T₁` topological space `X`, the one-point sublocale
`Sublocale.codenseSublocale (spacePointElement x)` coincides with
`Sublocale.closedSublocale (spacePointElement x)`. -/
theorem codenseSublocale_eq_closedSublocale_of_t1Space {X : Type*} [TopologicalSpace X]
    [T1Space X] (x : X) :
    Sublocale.codenseSublocale (spacePointElement x) =
      Sublocale.closedSublocale (spacePointElement x) := by
  rw [← inducedSublocale_singleton, inducedSublocale_of_isClosed isClosed_singleton]
  congr 1
  apply TopologicalSpace.Opens.ext
  change ({x} : Set X)ᶜ = (closure ({x} : Set X))ᶜ
  rw [closure_singleton]

/-- On a Hausdorff (`T₂`) space `X`, for every meet-prime `p : TopologicalSpace.Opens X`, the
one-point sublocale `Sublocale.codenseSublocale p` equals `Sublocale.closedSublocale p`. -/
theorem codenseSublocale_infPrime_eq_closedSublocale {X : Type*} [TopologicalSpace X]
    [T2Space X] {p : TopologicalSpace.Opens X} (hp : InfPrime p) :
    Sublocale.codenseSublocale p = Sublocale.closedSublocale p := by
  obtain ⟨x, rfl, -⟩ := existsUnique_spacePointElement_eq_of_infPrime hp
  exact codenseSublocale_eq_closedSublocale_of_t1Space x

/-- For any meet-prime `p : L` in a frame `L`, the only sublocales contained in
`Sublocale.codenseSublocale p` are `⊥` and `Sublocale.codenseSublocale p` itself. -/
theorem eq_bot_or_eq_codenseSublocale_of_le_of_infPrime {L : Type*} [Order.Frame L] {p : L}
    (hp : InfPrime p) {B : Sublocale L} (hB : B ≤ Sublocale.codenseSublocale p) :
    B = ⊥ ∨ B = Sublocale.codenseSublocale p := by
  by_cases hpB : p ∈ B
  · refine Or.inr (le_antisymm hB fun u hu ↦ ?_)
    rw [← SetLike.mem_coe, Sublocale.coe_codenseSublocale_of_infPrime hp,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact B.top_mem
    · exact hpB
  · refine Or.inl (le_bot_iff.mp fun u hu ↦ ?_)
    have hmem : u ∈ ((Sublocale.codenseSublocale p : Sublocale L) : Set L) := hB hu
    rw [Sublocale.coe_codenseSublocale_of_infPrime hp, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact Sublocale.mem_bot_iff.mpr rfl
    · exact absurd hu hpB

/-- On a Hausdorff space `X` with no isolated points (`∀ x : X, ¬ IsOpen ({x} : Set X)`), every
one-point sublocale `Sublocale.codenseSublocale p` (`hp : InfPrime p`) of
`TopologicalSpace.Opens X` is non-void, closed, and nowhere dense. -/
theorem isClosed_and_isNowhereDense_codenseSublocale_of_t2Space {X : Type*} [TopologicalSpace X]
    [T2Space X] (h_no_iso : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {p : TopologicalSpace.Opens X} (hp : InfPrime p) :
    Sublocale.codenseSublocale p ≠ ⊥ ∧
      IsClosedSublocale (Sublocale.codenseSublocale p) ∧
      IsNowhereDenseSublocale (Sublocale.codenseSublocale p) := by
  obtain ⟨x, rfl, -⟩ := existsUnique_spacePointElement_eq_of_infPrime hp
  have h_eq_cl := codenseSublocale_eq_closedSublocale_of_t1Space x
  have h_ind := (inducedSublocale_singleton x).symm
  have hnd_set : IsNowhereDense ({x} : Set X) := by
    rw [IsNowhereDense, closure_singleton, Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
    have hint_eq : interior ({x} : Set X) = {x} :=
      Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr (hyx ▸ hy))
    exact h_no_iso x (hint_eq ▸ isOpen_interior)
  refine ⟨?_, h_eq_cl ▸ isClosedSublocale_closedSublocale _,
    h_ind ▸ isNowhereDense_iff_isNowhereDenseSublocale_inducedSublocale.mp hnd_set⟩
  rw [h_eq_cl, closedSublocale_ne_bot_iff]
  exact hp.ne_top

/-- On a Hausdorff space `X` with no isolated points, every one-point sublocale
`Sublocale.codenseSublocale p` (`hp : InfPrime p`) of `TopologicalSpace.Opens X` that is almost
inaccessible with respect to itself is maximal nowhere dense. -/
theorem isMaximalNowhereDense_codenseSublocale_of_t2Space {X : Type*} [TopologicalSpace X]
    [T2Space X] (h_no_iso : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {p : TopologicalSpace.Opens X} (hp : InfPrime p)
    (h_ainac : IsAlmostInaccessibleSublocale
      (Sublocale.codenseSublocale p) (Sublocale.codenseSublocale p)) :
    IsMaximalNowhereDense (Sublocale.codenseSublocale p) := by
  obtain ⟨hne, _, hnd⟩ := isClosed_and_isNowhereDense_codenseSublocale_of_t2Space h_no_iso hp
  exact h_ainac.isMaximalNowhereDense_of_self hne hnd

/-- On a Hausdorff space `X` with no isolated points, every one-point sublocale
`Sublocale.codenseSublocale p` (`hp : InfPrime p`) of `TopologicalSpace.Opens X` that is almost
inaccessible with respect to itself is homogeneous maximal nowhere dense. -/
theorem isHomogeneousMaximalNowhereDense_codenseSublocale_of_t2Space {X : Type*}
    [TopologicalSpace X] [T2Space X] (h_no_iso : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {p : TopologicalSpace.Opens X} (hp : InfPrime p)
    (h_ainac : IsAlmostInaccessibleSublocale
      (Sublocale.codenseSublocale p) (Sublocale.codenseSublocale p)) :
    IsHomogeneousMaximalNowhereDense (Sublocale.codenseSublocale p) := by
  obtain ⟨hne, hcl, hnd⟩ := isClosed_and_isNowhereDense_codenseSublocale_of_t2Space h_no_iso hp
  have hmnd : IsMaximalNowhereDense (Sublocale.codenseSublocale p) :=
    h_ainac.isMaximalNowhereDense_of_self hne hnd
  refine isHomogeneousMaximalNowhereDense_iff.mpr ⟨hcl, hnd, fun A hAF hA_ne ↦ ?_⟩
  rcases eq_bot_or_eq_codenseSublocale_of_le_of_infPrime hp hAF.le with rfl | rfl
  · exact absurd rfl hA_ne
  · exact hmnd

/-- Euclidean `ℝ` has no isolated points (`¬ IsOpen ({x} : Set ℝ)` for every `x : ℝ`). -/
theorem not_isOpen_singleton_real (x : ℝ) : ¬ IsOpen ({x} : Set ℝ) := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x (Set.mem_singleton x)
  have hmem : x + ε / 2 ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have heq : x + ε / 2 = x := Set.mem_singleton_iff.mp (hball hmem)
  linarith

/-- On Euclidean `ℝ`, every one-point sublocale `Sublocale.codenseSublocale (spacePointElement x)`
is non-void, closed, and nowhere dense in `TopologicalSpace.Opens ℝ`, while at `x = 0` it is not
almost inaccessible in itself (witnessing that the self-almost-inaccessibility hypothesis in
`isMaximalNowhereDense_codenseSublocale_of_t2Space` is non-tautological). -/
theorem codenseSublocale_opens_real_properties :
    (∀ x : ℝ,
      Sublocale.codenseSublocale (spacePointElement x) ≠ ⊥ ∧
        IsClosedSublocale (Sublocale.codenseSublocale (spacePointElement x)) ∧
        IsNowhereDenseSublocale (Sublocale.codenseSublocale (spacePointElement x))) ∧
    ¬ IsAlmostInaccessibleSublocale
        (Sublocale.codenseSublocale (spacePointElement (0 : ℝ)))
        (Sublocale.codenseSublocale (spacePointElement (0 : ℝ))) := by
  refine ⟨fun x ↦ isClosed_and_isNowhereDense_codenseSublocale_of_t2Space
    not_isOpen_singleton_real (infPrime_spacePointElement x), fun h_ainac ↦ ?_⟩
  have hp := infPrime_spacePointElement (0 : ℝ)
  have h_eq := codenseSublocale_eq_closedSublocale_of_t1Space (0 : ℝ)
  have hp_ainac : IsAlmostInaccessiblePoint (spacePointElement (0 : ℝ))
      (inducedSublocale ({(0 : ℝ)} : Set ℝ)) := by
    rw [inducedSublocale_singleton, h_eq, isAlmostInaccessiblePoint_closedSublocale_self_iff hp,
      ← h_eq]
    exact h_ainac
  have hset := isAlmostInaccessiblePointSet_iff_spacePointElement.mpr hp_ainac
  let S : Set ℝ := Set.range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have h0_notMem : (0 : ℝ) ∉ S := fun ⟨n, hn⟩ ↦ one_div_ne_zero (Nat.cast_add_one_pos n).ne' hn
  have h0_cl : (0 : ℝ) ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
    exact ⟨(1 : ℝ) / ((n : ℝ) + 1), ⟨n, rfl⟩,
      by rwa [dist_zero_left, Real.norm_eq_abs, abs_of_pos hpos]⟩
  have hcl_S : closure S = S ∪ {0} := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_)
      (Set.union_subset subset_closure (Set.singleton_subset_iff.mpr h0_cl))
    by_cases hy0 : y = 0
    · exact Or.inr (Set.mem_singleton_iff.mpr hy0)
    · refine Or.inl ?_
      by_contra hyS
      let δ : ℝ := |y| / 2
      have hδ_pos : 0 < δ := half_pos (abs_pos.mpr hy0)
      have hfin : {n : ℕ | δ ≤ (1 : ℝ) / ((n : ℝ) + 1)}.Finite := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        refine (Set.finite_Iio N).subset fun n hn ↦ ?_
        by_contra hn_not
        have hle : N ≤ n := not_lt.mp hn_not
        have hpos : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
        have h1 : 1 / δ < (n : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast le_trans hle (Nat.le_succ n))
        have h2 : (n : ℝ) + 1 ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr
          ((mul_comm ((n : ℝ) + 1) δ) ▸ (le_div_iff₀ hpos).mp hn)
        linarith
      let T : Set ℝ := (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ''
        {n : ℕ | δ ≤ (1 : ℝ) / ((n : ℝ) + 1)}
      have hT_cl : IsClosed T := (hfin.image _).isClosed
      have hy_not_T : y ∉ T := fun ⟨n, _, hny⟩ ↦ hyS ⟨n, hny⟩
      have hU_open : IsOpen (Metric.ball y δ ∩ Tᶜ) := Metric.isOpen_ball.inter hT_cl.isOpen_compl
      have hy_U : y ∈ Metric.ball y δ ∩ Tᶜ := ⟨Metric.mem_ball_self hδ_pos, hy_not_T⟩
      obtain ⟨z, ⟨hz_ball, hz_not_T⟩, ⟨n, rfl⟩⟩ := mem_closure_iff.mp hy _ hU_open hy_U
      have h_lt : (1 : ℝ) / ((n : ℝ) + 1) < δ :=
        lt_of_not_ge fun hge ↦ hz_not_T ⟨n, hge, rfl⟩
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
      rw [Metric.mem_ball, Real.dist_eq] at hz_ball
      have habs : |y| - |(1 : ℝ) / ((n : ℝ) + 1)| ≤ |(1 : ℝ) / ((n : ℝ) + 1) - y| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub y _
      rw [abs_of_pos hpos] at habs
      dsimp [δ] at h_lt hz_ball
      linarith
  have hN_cnd : IsClosedNowhereDenseSetIn S ({(0 : ℝ)} : Set ℝ)ᶜ := by
    rw [isClosedNowhereDenseSetIn_iff_exists_isClosed]
    refine ⟨⟨closure S, isClosed_closure, ?_⟩, fun U hU hUS ↦ ?_⟩
    · rw [hcl_S, Set.union_inter_distrib_right, Set.inter_compl_self, Set.union_empty]
      refine (Set.inter_eq_left.mpr fun z hz ↦ ?_).symm
      exact Set.mem_compl_singleton_iff.mpr fun h0 ↦ h0_notMem (h0 ▸ hz)
    · rw [Set.eq_empty_iff_forall_notMem]
      intro z ⟨hzU, hz0⟩
      have hmem := hUS ⟨hzU, hz0⟩
      rw [hcl_S] at hmem
      have hzS : z ∈ S := hmem.resolve_right hz0
      obtain ⟨n, rfl⟩ := hzS
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU _ hzU
      let ε : ℝ := min (r / 2) ((1 : ℝ) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)))
      have hpos1 : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have hpos2 : 0 < (n : ℝ) + 2 := by positivity
      have hε_pos : 0 < ε := lt_min (half_pos hr) (by positivity)
      let w : ℝ := (1 : ℝ) / ((n : ℝ) + 1) - ε
      have hw_ball : w ∈ Metric.ball ((1 : ℝ) / ((n : ℝ) + 1)) r := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub : w - (1 : ℝ) / ((n : ℝ) + 1) = -ε := by ring
        rw [hsub, abs_neg, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      have hw_pos : 0 < w := by
        have hle : ε ≤ (1 : ℝ) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := min_le_right _ _
        have hlt :
            (1 : ℝ) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) < (1 : ℝ) / ((n : ℝ) + 1) := by
          apply one_div_lt_one_div_of_lt hpos1
          nlinarith
        dsimp [w]; linarith
      have hw_mem := hUS ⟨hball hw_ball, Set.mem_compl_singleton_iff.mpr hw_pos.ne'⟩
      rw [hcl_S] at hw_mem
      obtain ⟨m, hm⟩ := hw_mem.resolve_right (Set.mem_compl_singleton_iff.mpr hw_pos.ne')
      dsimp only at hm
      have hlt_n : (1 : ℝ) / ((m : ℝ) + 1) < (1 : ℝ) / ((n : ℝ) + 1) := by
        rw [hm]; dsimp [w]; linarith
      have hnm : n < m := by
        by_contra! hmn
        have hle_m : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (Nat.cast_add_one_pos m)
            (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
      have hm_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ (1 : ℝ) / ((n : ℝ) + 2) := by
        have hle_cast : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
          have : n + 1 ≤ m := hnm
          exact_mod_cast Nat.add_le_add_right this 1
        exact one_div_le_one_div_of_le hpos2 hle_cast
      have hdiff : (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2) =
          (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        field_simp; ring
      have hε_le : ε ≤ (1 : ℝ) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := min_le_right _ _
      have hgap : (1 : ℝ) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) <
          (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        apply one_div_lt_one_div_of_lt (mul_pos hpos1 hpos2)
        nlinarith
      dsimp [w] at hm
      linarith
  have h0_mem_cl := (isAlmostInaccessiblePointSet_iff_mem_closure.mp hset).2 S hN_cnd
  have hemp : ({(0 : ℝ)} : Set ℝ) ∩ (closure S)ᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz0, hzn⟩ ↦
      hzn (Set.mem_singleton_iff.mp hz0 ▸ h0_cl)
  rw [hemp, closure_empty] at h0_mem_cl
  exact h0_mem_cl

private def IsCrowdedTopologyOnReal (τ : Set (Set ℝ)) : Prop :=
  (∀ U : Set ℝ, IsOpen U → U ∈ τ) ∧
    Set.univ ∈ τ ∧
    (∀ ⦃U V : Set ℝ⦄, U ∈ τ → V ∈ τ → U ∩ V ∈ τ) ∧
    (∀ ⦃𝒜 : Set (Set ℝ)⦄, 𝒜 ⊆ τ → ⋃₀ 𝒜 ∈ τ) ∧
    ∀ x : ℝ, ({x} : Set ℝ) ∉ τ

/-- Hewitt's maximal crowded Hausdorff refinement of `ℝ` furnishes a genuine Hausdorff space
`(ℝ, t)` with no isolated points and a meet-prime point `p : @TopologicalSpace.Opens ℝ t` whose
one-point sublocale `Sublocale.codenseSublocale p` is almost inaccessible (in fact inaccessible)
in itself, jointly witnessing all hypotheses of
`isMaximalNowhereDense_codenseSublocale_of_t2Space` and
`isHomogeneousMaximalNowhereDense_codenseSublocale_of_t2Space`. -/
theorem exists_crowded_t2Space_almostInaccessible_codenseSublocale :
    ∃ t : TopologicalSpace ℝ,
      @T2Space ℝ t ∧
      (∀ x : ℝ, ¬ @IsOpen ℝ t ({x} : Set ℝ)) ∧
      ∃ p : @TopologicalSpace.Opens ℝ t,
        InfPrime p ∧
        IsInaccessibleSublocale (Sublocale.codenseSublocale p) (Sublocale.codenseSublocale p) ∧
        IsAlmostInaccessibleSublocale
          (Sublocale.codenseSublocale p) (Sublocale.codenseSublocale p) ∧
        IsHomogeneousMaximalNowhereDense (Sublocale.codenseSublocale p) := by
  let τ₀ : Set (Set ℝ) := {U : Set ℝ | IsOpen U}
  have hτ₀ : IsCrowdedTopologyOnReal τ₀ := by
    dsimp only [IsCrowdedTopologyOnReal, τ₀]
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun _ h ↦ h, isOpen_univ, fun _ _ hU hV ↦ hU.inter hV,
      fun _ h𝒜 ↦ isOpen_sUnion h𝒜, not_isOpen_singleton_real⟩
  obtain ⟨τ, -, hmax⟩ := zorn_subset_nonempty {σ : Set (Set ℝ) | IsCrowdedTopologyOnReal σ}
    (fun c hc hchain hc_ne ↦ by
      obtain ⟨σ₀, hσ₀⟩ := hc_ne
      let B : Set (Set ℝ) := ⋃₀ c
      let ub : Set (Set ℝ) := {W : Set ℝ | ∃ 𝒜 ⊆ B, W = ⋃₀ 𝒜}
      have hB_univ : Set.univ ∈ B := ⟨σ₀, hσ₀, (hc hσ₀).2.1⟩
      have hB_inter : ∀ ⦃U V : Set ℝ⦄, U ∈ B → V ∈ B → U ∩ V ∈ B := by
        rintro U V ⟨σ₁, hσ₁, hU⟩ ⟨σ₂, hσ₂, hV⟩
        rcases hchain.total hσ₁ hσ₂ with h12 | h21
        · exact ⟨σ₂, hσ₂, (hc hσ₂).2.2.1 (h12 hU) hV⟩
        · exact ⟨σ₁, hσ₁, (hc hσ₁).2.2.1 hU (h21 hV)⟩
      refine ⟨ub, ⟨?_, ?_, ?_, ?_, ?_⟩, fun σ hσ U hU ↦ ⟨{U}, ?_, (Set.sUnion_singleton U).symm⟩⟩
      · intro U hU
        exact ⟨{U}, Set.singleton_subset_iff.mpr ⟨σ₀, hσ₀, (hc hσ₀).1 U hU⟩,
          (Set.sUnion_singleton U).symm⟩
      · exact ⟨{Set.univ}, Set.singleton_subset_iff.mpr hB_univ, (Set.sUnion_singleton _).symm⟩
      · rintro _ _ ⟨𝒜₁, h𝒜₁, rfl⟩ ⟨𝒜₂, h𝒜₂, rfl⟩
        refine ⟨{Z : Set ℝ | ∃ U ∈ 𝒜₁, ∃ V ∈ 𝒜₂, Z = U ∩ V}, ?_, ?_⟩
        · rintro _ ⟨U, hU, V, hV, rfl⟩; exact hB_inter (h𝒜₁ hU) (h𝒜₂ hV)
        · ext z; simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_ofPred_eq]
          exact ⟨fun ⟨⟨U, hU, hzU⟩, ⟨V, hV, hzV⟩⟩ ↦ ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, hzU, hzV⟩,
            by rintro ⟨_, ⟨U, hU, V, hV, rfl⟩, hzU, hzV⟩; exact ⟨⟨U, hU, hzU⟩, ⟨V, hV, hzV⟩⟩⟩
      · intro 𝒢 h𝒢
        choose 𝒜 h𝒜_sub h𝒜_eq using fun W (hW : W ∈ 𝒢) ↦ h𝒢 hW
        refine ⟨⋃ W, ⋃ hW : W ∈ 𝒢, 𝒜 W hW, ?_, ?_⟩
        · rintro Z hz
          simp only [Set.mem_iUnion] at hz
          obtain ⟨W, hW, hzA⟩ := hz
          exact h𝒜_sub W hW hzA
        · ext z
          simp only [Set.mem_sUnion, Set.mem_iUnion]
          refine ⟨fun ⟨W, hW, hzW⟩ ↦ ?_, fun ⟨U, ⟨W, hW, hUA⟩, hzU⟩ ↦ ⟨W, hW, ?_⟩⟩
          · rw [h𝒜_eq W hW, Set.mem_sUnion] at hzW
            obtain ⟨U, hUA, hzU⟩ := hzW
            exact ⟨U, ⟨W, hW, hUA⟩, hzU⟩
          · rw [h𝒜_eq W hW, Set.mem_sUnion]; exact ⟨U, hUA, hzU⟩
      · rintro x ⟨𝒜, h𝒜, hx_eq⟩
        have hx_mem : x ∈ ⋃₀ 𝒜 := hx_eq ▸ Set.mem_singleton x
        obtain ⟨U, hUA, hxU⟩ := hx_mem
        have hUx : U = {x} := Set.Subset.antisymm
          ((Set.subset_sUnion_of_mem hUA).trans hx_eq.symm.subset)
          (Set.singleton_subset_iff.mpr hxU)
        obtain ⟨σ, hσ, hUσ⟩ := h𝒜 hUA
        exact (hc hσ).2.2.2.2 x (hUx ▸ hUσ)
      · exact Set.singleton_subset_iff.mpr ⟨σ, hσ, hU⟩)
    τ₀ hτ₀
  have hτ : IsCrowdedTopologyOnReal τ := hmax.prop
  have h_empty_τ : (∅ : Set ℝ) ∈ τ := hτ.1 ∅ isOpen_empty
  have h_std_t2 : ∀ ⦃x y : ℝ⦄, x ≠ y →
      ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
    fun _ _ hxy ↦ t2_separation hxy
  have hτ_union : ∀ ⦃A B : Set ℝ⦄, A ∈ τ → B ∈ τ → A ∪ B ∈ τ := fun A B hA hB ↦ by
    rw [← Set.sUnion_pair]
    exact hτ.2.2.2.1 (by rintro _ (rfl | rfl) <;> assumption)
  let t : TopologicalSpace ℝ :=
    { IsOpen := (· ∈ τ)
      isOpen_univ := hτ.2.1
      isOpen_inter := fun _ _ hU hV ↦ hτ.2.2.1 hU hV
      isOpen_sUnion := fun _ h𝒜 ↦ hτ.2.2.2.1 h𝒜 }
  have ht2 : @T2Space ℝ t :=
    { t2 := fun x y hxy ↦ by
        obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := h_std_t2 hxy
        exact ⟨U, V, hτ.1 U hU, hτ.1 V hV, hxU, hyV, hdisj⟩ }
  have h_no_iso : ∀ x : ℝ, ¬ @IsOpen ℝ t ({x} : Set ℝ) := hτ.2.2.2.2
  have h_submax : ∀ D : Set ℝ, @Dense ℝ t D → @IsOpen ℝ t D := by
    intro D hD
    let τ' : Set (Set ℝ) :=
      {W : Set ℝ | ∃ U ∈ τ, ∃ V ∈ τ, W = U ∪ (V ∩ D)}
    have h_sub : τ ⊆ τ' := fun U hU ↦ ⟨U, hU, ∅, h_empty_τ, by simp⟩
    have hτ' : IsCrowdedTopologyOnReal τ' := by
      refine ⟨fun U hU ↦ h_sub (hτ.1 U hU),
        ⟨Set.univ, hτ.2.1, ∅, h_empty_τ, by simp⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨U₁, hU₁, V₁, hV₁, rfl⟩ ⟨U₂, hU₂, V₂, hV₂, rfl⟩
        refine ⟨U₁ ∩ U₂, hτ.2.2.1 hU₁ hU₂,
          (U₁ ∩ V₂) ∪ (V₁ ∩ U₂) ∪ (V₁ ∩ V₂),
          hτ_union (hτ_union (hτ.2.2.1 hU₁ hV₂) (hτ.2.2.1 hV₁ hU₂)) (hτ.2.2.1 hV₁ hV₂), ?_⟩
        ext z; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
      · intro 𝒜 h𝒜
        choose U hU V hV hW using fun W (hW : W ∈ 𝒜) ↦ h𝒜 hW
        refine ⟨⋃₀ {Z : Set ℝ | ∃ W, ∃ hW : W ∈ 𝒜, Z = U W hW},
          hτ.2.2.2.1 (by rintro _ ⟨W, hW, rfl⟩; exact hU W hW),
          ⋃₀ {Z : Set ℝ | ∃ W, ∃ hW : W ∈ 𝒜, Z = V W hW},
          hτ.2.2.2.1 (by rintro _ ⟨W, hW, rfl⟩; exact hV W hW), ?_⟩
        ext z
        simp only [Set.mem_sUnion, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨W, hWA, hzW⟩ ↦ ?_, ?_⟩
        · rw [hW W hWA] at hzW
          rcases hzW with hzU | ⟨hzV, hzD⟩
          · exact Or.inl ⟨U W hWA, ⟨W, hWA, rfl⟩, hzU⟩
          · exact Or.inr ⟨⟨V W hWA, ⟨W, hWA, rfl⟩, hzV⟩, hzD⟩
        · rintro (⟨_, ⟨W, hWA, rfl⟩, hzU⟩ | ⟨⟨_, ⟨W, hWA, rfl⟩, hzV⟩, hzD⟩)
          · exact ⟨W, hWA, (hW W hWA).symm ▸ Or.inl hzU⟩
          · exact ⟨W, hWA, (hW W hWA).symm ▸ Or.inr ⟨hzV, hzD⟩⟩
      · rintro x ⟨U, hU, V, hV, hx_eq⟩
        have hU_sub : U ⊆ {x} := Set.subset_union_left.trans hx_eq.symm.subset
        rcases U.eq_empty_or_nonempty with rfl | ⟨y, hyU⟩
        · rw [Set.empty_union] at hx_eq
          have hxV : x ∈ V := (hx_eq ▸ Set.mem_singleton x).1
          let _ : TopologicalSpace ℝ := t
          let _ : T2Space ℝ := ht2
          have hV_open : IsOpen V := hV
          have hVx_open : IsOpen (V \ {x}) := hV_open.sdiff isClosed_singleton
          rcases (V \ {x}).eq_empty_or_nonempty with hemp | hne
          · have hVx : V = {x} := Set.Subset.antisymm
              (fun z hz ↦ Classical.byContradiction fun hzx ↦
                Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, hzx⟩)
              (Set.singleton_subset_iff.mpr hxV)
            exact h_no_iso x (hVx ▸ hV)
          · obtain ⟨z, hzVx, hzD⟩ := hD.inter_open_nonempty (V \ {x}) hVx_open hne
            have hz_mem : z ∈ V ∩ D := ⟨hzVx.1, hzD⟩
            exact hzVx.2 (hx_eq ▸ hz_mem)
        · have hUx : U = {x} := Set.Subset.antisymm hU_sub
            (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (hU_sub hyU) ▸ hyU))
          exact h_no_iso x (hUx ▸ hU)
    have h_eq : τ' = τ := Set.Subset.antisymm (hmax.le_of_ge hτ' h_sub) h_sub
    change D ∈ τ
    rw [← h_eq]
    exact ⟨∅, h_empty_τ, Set.univ, hτ.2.1, by simp⟩
  let _ : TopologicalSpace ℝ := t
  let _ : T2Space ℝ := ht2
  let p : TopologicalSpace.Opens ℝ := spacePointElement (0 : ℝ)
  have hp : InfPrime p := infPrime_spacePointElement (0 : ℝ)
  have h_eq_cl : Sublocale.codenseSublocale p = Sublocale.closedSublocale p :=
    codenseSublocale_eq_closedSublocale_of_t1Space (0 : ℝ)
  obtain ⟨_, _, hnd⟩ := isClosed_and_isNowhereDense_codenseSublocale_of_t2Space h_no_iso hp
  have hinac : IsInaccessibleSublocale (Sublocale.codenseSublocale p)
      (Sublocale.codenseSublocale p) := by
    rw [isInaccessibleSublocale_iff_forall_isDenseElementIn_le_openSublocale le_rfl]
    intro a ha
    have h_op_dense : ((⊤ : Sublocale (TopologicalSpace.Opens ℝ)) \
        Sublocale.codenseSublocale p).IsDense := by
      rw [h_eq_cl, top_sdiff', ← Sublocale.closure_closedSublocale p]
      exact isNowhereDenseSublocale_hnot_closure_iff.mp (h_eq_cl ▸ hnd)
    obtain ⟨ha_mem, ha_dense⟩ := (isDenseElementIn_of_isDense_iff h_op_dense).mp ha
    rw [h_eq_cl, top_sdiff', supplement_closedSublocale,
      Sublocale.mem_openSublocale_iff] at ha_mem
    have h_dense_a : Dense (a : Set ℝ) := by
      rw [dense_iff_inter_open]
      rintro V hV ⟨z, hzV⟩
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hbot : a ⊓ ⟨V, hV⟩ = ⊥ :=
        TopologicalSpace.Opens.ext (by simpa [Set.inter_comm] using hdisj)
      have hV_bot := isDenseElement_iff_forall_inf_eq_bot.mp ha_dense ⟨V, hV⟩ hbot
      exact Set.eq_empty_iff_forall_notMem.mp (congrArg SetLike.coe hV_bot) z hzV
    have h_dense_D : Dense ({(0 : ℝ)} ∪ (a : Set ℝ)) := h_dense_a.mono Set.subset_union_right
    let W : TopologicalSpace.Opens ℝ := ⟨{(0 : ℝ)} ∪ (a : Set ℝ), h_submax _ h_dense_D⟩
    have hWp : W ⊓ p ≤ a := by
      intro z ⟨hzW, hzp⟩
      have hzp' : z ∈ spacePointElement (0 : ℝ) := hzp
      have hz0 : z ≠ 0 := fun h0 ↦
        notMem_spacePointElement_self (0 : ℝ) (by rwa [h0] at hzp')
      exact hzW.resolve_left (Set.mem_singleton_iff.not.mpr hz0)
    have hWa : W ≤ a := (le_himp_iff.mpr hWp).trans_eq ha_mem
    have h0a : (0 : ℝ) ∈ a := hWa (Or.inl (Set.mem_singleton 0))
    have h_not_le : ¬ a ≤ p := fun hap ↦ notMem_spacePointElement_self (0 : ℝ) (hap h0a)
    have hp_open : p ∈ Sublocale.openSublocale a :=
      (Sublocale.infPrime_mem_openSublocale_iff hp).mpr h_not_le
    intro u hu
    rw [← SetLike.mem_coe, Sublocale.coe_codenseSublocale_of_infPrime hp, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact (Sublocale.openSublocale a).top_mem
    · exact hp_open
  have hainac := hinac.isAlmostInaccessibleSublocale
  exact ⟨t, ht2, h_no_iso, p, hp, hinac, hainac,
    isHomogeneousMaximalNowhereDense_codenseSublocale_of_t2Space h_no_iso hp hainac⟩

end HausdorffOnePointSublocales

/-! ### Regular-closedness in complemented nowhere dense supersublocales -/

section RegularClosedInComplemented

variable {L : Type*} [Order.Frame L]

/-- Every homogeneous maximal nowhere dense sublocale `F` contained in a complemented nowhere
dense sublocale `A` of `L` is `A`-regular-closed. -/
theorem isRegularClosedIn_of_isComplementedSublocale
    {F A : Sublocale L} (hF : IsHomogeneousMaximalNowhereDense F)
    (hA_compl : IsComplementedSublocale A) (hA_nd : IsNowhereDenseSublocale A) (hFA : F ≤ A) :
    IsRegularClosedIn F A := by
  set U : Sublocale L := interiorIn A F
  have hUcl_le_F : U.closure ≤ F :=
    (Sublocale.closure_mono (interiorIn_le A F)).trans_eq
      (isClosedSublocale_iff_closure_eq.mp hF.isClosedSublocale)
  have hclIn : closureIn A U = U.closure := by
    rw [closureIn_def]; exact inf_eq_right.mpr (hUcl_le_F.trans hFA)
  suffices hF_eq : F = U.closure from
    isRegularClosedIn_iff.mpr ⟨U, isOpenSublocaleIn_interiorIn A F, hF_eq.trans hclIn.symm⟩
  by_contra hne
  have hnot_le : ¬ F ≤ U.closure := fun hle ↦ hne (le_antisymm hle hUcl_le_F)
  set B : Sublocale L := F ⊓ ￢U.closure
  have hB_ne : B ≠ ⊥ := fun hbot ↦
    hnot_le ((isComplementedSublocale_closure U).le_iff_inf_hnot_eq_bot.mpr hbot)
  have hB_openF : IsOpenSublocaleIn B F :=
    isOpenSublocaleIn_iff.mpr ⟨U.toNucleus ⊥,
      by rw [← hnot_closure_eq_openSublocale_toNucleus_bot]⟩
  have hF_lin : IsLinearSublocale F :=
    hF.isClosedSublocale.isComplementedSublocale.isLinearSublocale
  have hF_inf_hnotA : F ⊓ ￢A = ⊥ := hA_compl.le_iff_inf_hnot_eq_bot.mp hFA
  have hB_le : B ≤ F ⊓ (A \ F).closure := by
    calc B
      _ ≤ F ⊓ ￢U := inf_le_inf_left F (hnot_anti U.le_closure)
      _ = F ⊓ (￢A ⊔ ￢(￢(A \ F).closure)) := by
        rw [show U = A ⊓ ￢(A \ F).closure from interiorIn_eq_inf_hnot_closure_sdiff A F,
          hnot_inf_distrib]
      _ = F ⊓ (￢A ⊔ (A \ F).closure) := by
        rw [(isComplementedSublocale_closure (A \ F)).hnot_hnot_eq]
      _ = F ⊓ ￢A ⊔ F ⊓ (A \ F).closure := hF_lin.inf_sup
      _ = F ⊓ (A \ F).closure := by rw [hF_inf_hnotA, bot_sup_eq]
  have hB_le_int : B ≤ interiorIn F (F ⊓ (A \ F).closure) :=
    (le_interiorIn_iff hB_openF).mpr hB_le
  have hsdiff_dense : ((⊤ : Sublocale L) \ F).IsDense := by
    rw [top_sdiff', ← isClosedSublocale_iff_closure_eq.mp hF.isClosedSublocale]
    exact isNowhereDenseSublocale_hnot_closure_iff.mp hF.isNowhereDenseSublocale
  have hsdiff_nd : IsNowhereDenseIn (A \ F) ((⊤ : Sublocale L) \ F) :=
    (isNowhereDenseIn_of_isDense_iff hsdiff_dense).mpr
      ⟨sdiff_le_sdiff_right le_top, hA_nd.mono sdiff_le⟩
  have hB_ainac : IsAlmostInaccessibleSublocale B F :=
    isAlmostInaccessibleSublocale_of_le_hmnd hF inf_le_left
  have hbot := (isAlmostInaccessibleSublocale_iff_inf_interiorIn_eq_bot
    hF.isClosedSublocale.isComplementedSublocale inf_le_left).mp hB_ainac (A \ F) hsdiff_nd
  exact hB_ne ((inf_eq_left.mpr hB_le_int).symm.trans hbot)

/-- Concrete strict-inclusion witness on `Fin 3 × Fin 3`: `F₁ = Sublocale.closedSublocale (1, 1)`
is homogeneous maximal nowhere dense, and `F₂ = Sublocale.closedSublocale (1, 2)` is a proper
non-void `F₁`-clopen sublocale (`⊥ < F₂` and `F₂ < F₁`) that is both almost `F₂`-inaccessible and
`F₁`-regular-closed. -/
theorem closedSublocale_fin_three_prod_witness :
    let F₁ : Sublocale (Fin 3 × Fin 3) := Sublocale.closedSublocale ((1 : Fin 3), (1 : Fin 3))
    let F₂ : Sublocale (Fin 3 × Fin 3) := Sublocale.closedSublocale ((1 : Fin 3), (2 : Fin 3))
    IsHomogeneousMaximalNowhereDense F₁ ∧
      IsHomogeneousMaximalNowhereDense F₂ ∧
      ⊥ < F₂ ∧ F₂ < F₁ ∧
      IsClopenSublocaleIn F₂ F₁ ∧
      IsAlmostInaccessibleSublocale F₂ F₂ ∧
      IsRegularClosedIn F₂ F₁ := by
  dsimp only
  set F₁ : Sublocale (Fin 3 × Fin 3) := Sublocale.closedSublocale ((1 : Fin 3), (1 : Fin 3))
  set F₂ : Sublocale (Fin 3 × Fin 3) := Sublocale.closedSublocale ((1 : Fin 3), (2 : Fin 3))
  have hF₁_hmnd : IsHomogeneousMaximalNowhereDense F₁ := by
    rw [isHomogeneousMaximalNowhereDense_closedSublocale_iff]
    refine ⟨by rw [isDenseElement_iff]; decide, fun a ha ⟨y, hy, hle, hhimp⟩ ↦ ?_⟩
    rw [isDenseElement_iff] at hy
    rcases a with ⟨a₁, a₂⟩
    rcases y with ⟨y₁, y₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
      revert ha hy hle hhimp <;> decide
  have hF₂_cl : IsClosedSublocaleIn F₂ F₁ := by
    refine isClosedSublocaleIn_iff.mpr ⟨((0 : Fin 3), (2 : Fin 3)), ?_⟩
    rw [← closedSublocale_sup]
    rfl
  have hF₂_op : IsOpenSublocaleIn F₂ F₁ := by
    refine isOpenSublocaleIn_iff.mpr ⟨((2 : Fin 3), (1 : Fin 3)), ?_⟩
    ext ⟨z₁, z₂⟩
    simp only [F₁, F₂, Sublocale.mem_closedSublocale_iff, Sublocale.mem_inf,
      Sublocale.mem_openSublocale_iff]
    fin_cases z₁ <;> fin_cases z₂ <;> decide
  have hF₂_clopen : IsClopenSublocaleIn F₂ F₁ := isClopenSublocaleIn_iff.mpr ⟨hF₂_cl, hF₂_op⟩
  have hF₂_rc : IsRegularClosedIn F₂ F₁ := by
    refine isRegularClosedIn_iff.mpr ⟨F₂, hF₂_op, ?_⟩
    rw [closureIn_eq_closure_of_isClosedSublocale (isClosedSublocale_closedSublocale _)
      hF₂_cl.le, Sublocale.closure_closedSublocale]
  have hF₂_hmnd : IsHomogeneousMaximalNowhereDense F₂ := hF₁_hmnd.of_isRegularClosedIn hF₂_rc
  have hF₂_pos : ⊥ < F₂ := bot_lt_iff_ne_bot.mpr (closedSublocale_ne_bot_iff.mpr (by decide))
  have hF₂_lt_F₁ : F₂ < F₁ := by
    refine lt_of_le_of_ne hF₂_cl.le fun heq ↦ ?_
    have hmem : ((1 : Fin 3), (1 : Fin 3)) ∈ F₂ :=
      heq ▸ Sublocale.mem_closedSublocale_iff.mpr le_rfl
    rw [Sublocale.mem_closedSublocale_iff] at hmem
    revert hmem; decide
  exact ⟨hF₁_hmnd, hF₂_hmnd, hF₂_pos, hF₂_lt_F₁, hF₂_clopen,
    isAlmostInaccessibleSublocale_self_of_isClopenSublocaleIn hF₁_hmnd hF₂_clopen,
    isRegularClosedIn_of_isComplementedSublocale hF₂_hmnd
      (isComplementedSublocale_closedSublocale _) hF₁_hmnd.isNowhereDenseSublocale hF₂_lt_F₁.le⟩

end RegularClosedInComplemented

/-! ### Global six-way frame characterization and the three-element chain -/

section GlobalMaximalityEquivalence

private lemma IsClosedSublocale.inf {L : Type*} [Order.Frame L] {S T : Sublocale L}
    (hS : IsClosedSublocale S) (hT : IsClosedSublocale T) : IsClosedSublocale (S ⊓ T) := by
  obtain ⟨a, rfl⟩ := isClosedSublocale_iff.mp hS
  obtain ⟨b, rfl⟩ := isClosedSublocale_iff.mp hT
  exact isClosedSublocale_iff.mpr ⟨a ⊔ b, (closedSublocale_sup a b).symm⟩

/-- Six-way equivalence characterizing frames `L` in which every non-void nowhere dense sublocale
is maximal nowhere dense:
1. Every non-void nowhere dense sublocale of `L` is maximal nowhere dense.
2. Every non-void closed nowhere dense sublocale of `L` is maximal nowhere dense.
3. Every non-void open sublocale induced by a non-complemented element of `L` has maximal nowhere
   dense boundary.
4. Every non-void closed nowhere dense sublocale of `L` is homogeneous maximal nowhere dense.
5. Every non-void closed nowhere dense sublocale of `L` is almost inaccessible in itself.
6. Every non-void closed nowhere dense sublocale of `L` is inaccessible in itself. -/
theorem forall_isMaximalNowhereDense_tfae (L : Type*) [Order.Frame L] :
    List.TFAE
      [∀ F : Sublocale L, F ≠ ⊥ → IsNowhereDenseSublocale F → IsMaximalNowhereDense F,
       ∀ F : Sublocale L,
         F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F → IsMaximalNowhereDense F,
       ∀ x : L, ¬ IsComplementedElement x → Sublocale.openSublocale x ≠ ⊥ →
         IsMaximalNowhereDense (sublocaleBoundary (Sublocale.openSublocale x)),
       ∀ F : Sublocale L, F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
         IsHomogeneousMaximalNowhereDense F,
       ∀ F : Sublocale L, F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
         IsAlmostInaccessibleSublocale F F,
       ∀ F : Sublocale L, F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
         IsInaccessibleSublocale F F] := by
  tfae_have 1 → 2 := fun h1 F hne _ hnd ↦ h1 F hne hnd
  tfae_have 2 → 1 := by
    intro h2 F hne hnd
    have hcl_ne : F.closure ≠ ⊥ := fun hbot ↦ hne (le_bot_iff.mp (F.le_closure.trans_eq hbot))
    exact isMaximalNowhereDense_closure_iff.mp
      (h2 F.closure hcl_ne (isClosedSublocale_closure F)
        (isNowhereDenseSublocale_closure_iff.mpr hnd))
  tfae_have 2 → 3 := by
    rintro h2 x hx -
    rw [sublocaleBoundary_openSublocale]
    exact h2 _ (closedSublocale_ne_bot_iff.mpr (isComplementedElement_iff.not.mp hx))
      (isClosedSublocale_closedSublocale _)
      (isNowhereDenseSublocale_closedSublocale_iff.mpr (isDenseElement_sup_compl x))
  tfae_have 3 → 4 := by
    rintro h3 F - hF_cl hF_nd
    obtain ⟨x, rfl⟩ := isClosedSublocale_iff.mp hF_cl
    have hx_dense : IsDenseElement x := isNowhereDenseSublocale_closedSublocale_iff.mp hF_nd
    rw [isHomogeneousMaximalNowhereDense_closedSublocale_iff_forall_himp]
    intro y hyx
    have hyx_compl : (y ⇨ x)ᶜ = ⊥ := isDenseElement_iff.mp hx_dense.himp_right
    have hyx_sup : (y ⇨ x) ⊔ (y ⇨ x)ᶜ = y ⇨ x := by rw [hyx_compl, sup_bot_eq]
    have hnc : ¬ IsComplementedElement (y ⇨ x) := by
      rw [isComplementedElement_iff, hyx_sup]; exact hyx
    have hop_ne : Sublocale.openSublocale (y ⇨ x) ≠ ⊥ := by
      intro hbot
      have hbot_mem : (⊥ : L) ∈ Sublocale.openSublocale (y ⇨ x) := by
        rw [Sublocale.mem_openSublocale_iff, himp_bot]; exact hyx_compl
      have hbot_top : (⊥ : L) = ⊤ := Sublocale.mem_bot_iff.mp (hbot ▸ hbot_mem)
      exact hyx (eq_top_iff.mpr (hbot_top ▸ bot_le))
    have hmnd := h3 (y ⇨ x) hnc hop_ne
    rwa [sublocaleBoundary_openSublocale, hyx_sup] at hmnd
  tfae_have 4 → 5 := fun h4 F hne hcl hnd ↦ (h4 F hne hcl hnd).isAlmostInaccessibleSublocale_self
  tfae_have 5 → 6 := by
    rintro h5 F - hF_cl hF_nd
    refine isInaccessibleSublocale_iff.mpr ⟨le_rfl, fun N hN ↦ ?_⟩
    set G : Sublocale L := F ⊓ N.closure
    by_contra hG_ne
    have hG_cl : IsClosedSublocale G := hF_cl.inf (isClosedSublocale_closure N)
    have hG_nd : IsNowhereDenseSublocale G := hF_nd.mono inf_le_left
    have hG_ainac : IsAlmostInaccessibleSublocale G G := h5 G hG_ne hG_cl hG_nd
    have hsdiff_dense : ((⊤ : Sublocale L) \ G).IsDense := by
      rw [top_sdiff', ← isClosedSublocale_iff_closure_eq.mp hG_cl]
      exact isNowhereDenseSublocale_hnot_closure_iff.mp hG_nd
    have hN_in_G : IsNowhereDenseIn N ((⊤ : Sublocale L) \ G) :=
      (isNowhereDenseIn_of_isDense_iff hsdiff_dense).mpr
        ⟨hN.le.trans (sdiff_le_sdiff_left inf_le_left), hN.isNowhereDenseSublocale⟩
    have hG_le := (isAlmostInaccessibleSublocale_iff.mp hG_ainac).2 N hN_in_G
    have hmeet_bot : G ⊓ ((⊤ : Sublocale L) \ N.closure) = ⊥ := by
      rw [top_sdiff']
      exact le_bot_iff.mp ((inf_le_inf_right _ inf_le_right).trans_eq
        (isComplementedSublocale_closure N).inf_hnot_eq_bot)
    rw [hmeet_bot, closureIn_def, isClosedSublocale_iff_closure_eq.mp isClosedSublocale_bot,
      inf_bot_eq] at hG_le
    exact hG_ne (le_bot_iff.mp hG_le)
  tfae_have 6 → 2 := fun h6 F hne hcl hnd ↦
    (h6 F hne hcl hnd).isAlmostInaccessibleSublocale.isMaximalNowhereDense_of_self hne hnd
  tfae_finish

/-- Every non-void nowhere dense sublocale of `L` is maximal nowhere dense if and only if every
non-void closed nowhere dense sublocale of `L` is maximal nowhere dense. -/
theorem forall_isMaximalNowhereDense_iff_forall_isClosedSublocale {L : Type*} [Order.Frame L] :
    (∀ F : Sublocale L, F ≠ ⊥ → IsNowhereDenseSublocale F → IsMaximalNowhereDense F) ↔
      (∀ F : Sublocale L, F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
        IsMaximalNowhereDense F) :=
  (forall_isMaximalNowhereDense_tfae L).out 1 2

/-- Every non-void closed nowhere dense sublocale of `L` is maximal nowhere dense if and only if
every non-void open sublocale induced by a non-complemented element of `L` has maximal nowhere
dense boundary. -/
theorem forall_isClosed_isMaximalNowhereDense_iff_sublocaleBoundary {L : Type*} [Order.Frame L] :
    (∀ F : Sublocale L, F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
        IsMaximalNowhereDense F) ↔
      (∀ x : L, ¬ IsComplementedElement x → Sublocale.openSublocale x ≠ ⊥ →
        IsMaximalNowhereDense (sublocaleBoundary (Sublocale.openSublocale x))) :=
  (forall_isMaximalNowhereDense_tfae L).out 2 3

/-- Every non-void closed nowhere dense sublocale of `L` is maximal nowhere dense if and only if
every non-void closed nowhere dense sublocale of `L` is homogeneous maximal nowhere dense. -/
theorem forall_isClosed_isMaximalNowhereDense_iff_isHomogeneousMaximalNowhereDense {L : Type*}
    [Order.Frame L] :
    (∀ F : Sublocale L, F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
        IsMaximalNowhereDense F) ↔
      (∀ F : Sublocale L, F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
        IsHomogeneousMaximalNowhereDense F) :=
  (forall_isMaximalNowhereDense_tfae L).out 2 4

/-- Every non-void closed nowhere dense sublocale of `L` is maximal nowhere dense if and only if
every non-void closed nowhere dense sublocale of `L` is almost inaccessible in itself. -/
theorem forall_isClosed_isMaximalNowhereDense_iff_isAlmostInaccessibleSublocale {L : Type*}
    [Order.Frame L] :
    (∀ F : Sublocale L, F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
        IsMaximalNowhereDense F) ↔
      (∀ F : Sublocale L, F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
        IsAlmostInaccessibleSublocale F F) :=
  (forall_isMaximalNowhereDense_tfae L).out 2 5

/-- Every non-void closed nowhere dense sublocale of `L` is maximal nowhere dense if and only if
every non-void closed nowhere dense sublocale of `L` is inaccessible in itself. -/
theorem forall_isClosed_isMaximalNowhereDense_iff_isInaccessibleSublocale {L : Type*}
    [Order.Frame L] :
    (∀ F : Sublocale L, F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
        IsMaximalNowhereDense F) ↔
      (∀ F : Sublocale L, F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
        IsInaccessibleSublocale F F) :=
  (forall_isMaximalNowhereDense_tfae L).out 2 6

/-- On the non-Boolean three-element chain `Fin 3`, `Sublocale.closedSublocale (1 : Fin 3)` is the
unique non-void closed nowhere dense sublocale. -/
theorem isClosed_and_isNowhereDense_ne_bot_fin_three_iff {F : Sublocale (Fin 3)} :
    (F ≠ ⊥ ∧ IsClosedSublocale F ∧ IsNowhereDenseSublocale F) ↔
      F = Sublocale.closedSublocale (1 : Fin 3) where
  mp := by
    rintro ⟨hne, hcl, hnd⟩
    obtain ⟨x, rfl⟩ := isClosedSublocale_iff.mp hcl
    have hx_ne : x ≠ ⊤ := closedSublocale_ne_bot_iff.mp hne
    have hx_dense : xᶜ = ⊥ :=
      isDenseElement_iff.mp (isNowhereDenseSublocale_closedSublocale_iff.mp hnd)
    congr 1
    fin_cases x
    · exact absurd hx_dense (by decide)
    · rfl
    · exact absurd rfl hx_ne
  mpr := by
    rintro rfl
    exact ⟨closedSublocale_ne_bot_iff.mpr (by decide), isClosedSublocale_closedSublocale 1,
      isNowhereDenseSublocale_closedSublocale_iff.mpr (by rw [isDenseElement_iff]; decide)⟩

/-- The top element of `Fin 3` is compact (`IsCompactElement (⊤ : Fin 3)`). -/
theorem isCompactElement_top_fin_three : IsCompactElement (⊤ : Fin 3) := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  intro s hs
  classical
  refine ⟨s.toFinset, by simp, hs.trans ?_⟩
  exact sSup_le fun x hx ↦ @Finset.le_sup _ _ _ _ _ id x (Set.mem_toFinset.mpr hx)

/-- The non-Boolean three-element chain `Fin 3` satisfies all six equivalent conditions of
`forall_isMaximalNowhereDense_tfae`, and `Sublocale.closedSublocale (1 : Fin 3)` jointly witnesses
all hypotheses of `maximal_and_almostInaccessible_of_isClosed_isNowhereDense`. -/
theorem forall_isNowhereDense_isMaximalNowhereDense_fin_three :
    ¬ IsBooleanFrame (Fin 3) ∧
      (∀ F : Sublocale (Fin 3), F ≠ ⊥ → IsNowhereDenseSublocale F → IsMaximalNowhereDense F) ∧
      (∀ F : Sublocale (Fin 3), F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
        IsInaccessibleSublocale F F) ∧
      ∃ x ∈ Sublocale.closedSublocale (1 : Fin 3),
        ∀ N : Sublocale (Fin 3),
          IsNowhereDenseIn N ((⊤ : Sublocale (Fin 3)) \ Sublocale.closedSublocale (1 : Fin 3)) →
            x ∉ interiorIn (Sublocale.closedSublocale (1 : Fin 3))
              (N.closure ⊓ Sublocale.closedSublocale (1 : Fin 3)) := by
  have h2 : ∀ F : Sublocale (Fin 3), F ≠ ⊥ → IsClosedSublocale F → IsNowhereDenseSublocale F →
      IsMaximalNowhereDense F := fun F hne hcl hnd ↦ by
    rw [isClosed_and_isNowhereDense_ne_bot_fin_three_iff.mp ⟨hne, hcl, hnd⟩]
    exact isMaximalNowhereDense_closedSublocale_one_fin_three
  exact ⟨not_isBooleanFrame_fin_three,
    forall_isMaximalNowhereDense_iff_forall_isClosedSublocale.mpr h2,
    forall_isClosed_isMaximalNowhereDense_iff_isInaccessibleSublocale.mp h2,
    isMaximalNowhereDense_closedSublocale_one_fin_three.exists_mem_notMem_interiorIn_closure_inf
      isCompactElement_top_fin_three (isClosedSublocale_closedSublocale 1)⟩

end GlobalMaximalityEquivalence

end Papers.arxiv_2403_05508
